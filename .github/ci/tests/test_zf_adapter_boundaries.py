"""Keep named ZF adapters explicit and independent of the generic set-theory core."""

import json
from pathlib import Path
import unittest

from library_graph import closure, graph


ROOT = Path(__file__).resolve().parents[3]
ADAPTER = "OpenTuring.Theory.ZF.Adapters."
SET_THEORY = "OpenTuring.SetTheory."
NAMED_CLIENTS = {
    "ExpandedZFCContext": "ExpandedMembership",
    "Graphs.ModelEmbedding": "FoundationContext",
    "Membership.ZFC": "Membership",
    "Membership.ZFRank": "Membership",
    "Order.ModelHartogs": "FoundationContext",
}


class ZFAdapterBoundaries(unittest.TestCase):
    def test_set_theory_allowances_are_exact_named_client_edges(self):
        edges = graph(ROOT)
        layers = json.loads((ROOT / ".github/ci/import_layers.json").read_text())
        rule = next(rule for rule in layers["rules"] if rule["name"] == "Named set-theory adapters are explicit")
        expected = {SET_THEORY + name: [ADAPTER + adapter]
                    for name, adapter in NAMED_CLIENTS.items()}
        self.assertEqual(rule["allow_edges"], expected)
        self.assertFalse(rule.get("except"))
        actual = {name: sorted(d for d in deps if d.startswith("OpenTuring.Theory."))
                  for name, deps in edges.items() if name.startswith(SET_THEORY)}
        self.assertEqual({name: deps for name, deps in actual.items() if deps}, expected)

    def test_canonical_arithmetic_and_construction_do_not_load_zfc_or_fixed_nfu(self):
        edges = graph(ROOT)
        for adapter in ("Membership", "ExpandedMembership", "Construction", "FoundationContext", "FoundationOmega"):
            with self.subTest(adapter=adapter):
                reached = closure(edges, [ADAPTER + adapter])
                self.assertIn(ADAPTER + "Membership", reached)
                self.assertFalse(any(n.startswith("OpenTuring.Theory.NFU.") for n in reached))
                self.assertNotIn("OpenTuring.SetTheory.Membership.ZFC", reached)

    def test_square_recovery_chooses_zfc_only_at_the_adapter(self):
        edges = graph(ROOT)
        generic = closure(edges, ["OpenTuring.SetTheory.Rank.LimitEmbedding"])
        self.assertIn("OpenTuring.SetTheory.Classes.ActiveSets", generic)
        self.assertIn("OpenTuring.SetTheory.Axioms", generic)
        self.assertFalse(any(n.startswith("OpenTuring.Theory.") for n in generic))
        adapter = ADAPTER + "RecoveredZFC"
        self.assertIn("OpenTuring.Theory.ZF.Axioms", edges[adapter])
        for caller in ["OpenTuring.Theory.I3.RecoveredModel",
                       "OpenTuring.Calibration.Interpretation.InterpretationFacts"]:
            self.assertIn(adapter, edges[caller])

    def test_nfu_fixed_zf_stays_on_the_client_side(self):
        edges = graph(ROOT)
        direct = edges["OpenTuring.Theory.NFU.FixedZF"]
        self.assertIn(ADAPTER + "Construction", direct)
        self.assertIn("OpenTuring.Theory.NFU.GraphNaturals", direct)
        self.assertNotIn("OpenTuring.SetTheory.Membership.ZFC", closure(edges, direct))
