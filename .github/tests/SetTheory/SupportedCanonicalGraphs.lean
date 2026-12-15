module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.CanonicalMixedGraphProjections
import OpenTuring.SetTheory.Supported.TypedSingletonImages
import OpenTuring.SetTheory.Supported.TypedBijectionCongruence
import OpenTuring.SetTheory.Graphs.RelationReindexing
import OpenTuring.SetTheory.Supported.FiniteChainVectors
import OpenTuring.SetTheory.Supported.FourLevelFrameActions

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.matchValue_mem,
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.matchValue_inverse,
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.matchGraph_bijection,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.mixedImage_represented,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.mixedObject_extension,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.mixedImage_projections,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.mixedImage_aligned_shape,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonImage_extension_iff,
  `OpenTuring.SetTheory.Supported.Tower.TypedRelations.singletonPreimage_image,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.members_fixed]
run_cmd OTAxiomCheck.check .exact [] [
  `OpenTuring.SetTheory.Graphs.RelationBijection.total_reindex,
  `OpenTuring.SetTheory.Graphs.RelationBijection.onto_reindex,
  `OpenTuring.SetTheory.Graphs.RelationBijection.reflects_reindex]
