/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/Support/ZF192Support/Machine/RegisterProgram/TreeData.lean` in James
Chang's MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `ZF171/docs/provenance.md` for the contribution and license records.
-/
module

public import OpenTuring.RegisterMachine.Tree
public import Mathlib.Data.Nat.Notation

/-!
# ZF171 Program DAG, adapted from the `zf_173` Binary-Tree Data (`ZfThirdParty.TreeData`)

Replaced in place from James Chang's `ZF192` `TreeData.lean`. Note: `registerNode_0..13` retain
the 11-leaf `SHIFT` halt-test gadget structure inherited from `ZF192` (`EQ7` architecture),
while `registerNode_14..177` encode Google's 5-axiom `C_NEQ + G_B2` proof enumerator for `zf_173`.
-/

@[expose] public section

namespace ZF171.VM.TreeData

open OpenTuring.RegisterMachine

abbrev registerCount : ℕ := 9

def registerNode_0 : ProgramTree registerCount := .leaf (.dec ⟨5, by decide⟩)
def registerNode_1 : ProgramTree registerCount := .leaf (.dec ⟨6, by decide⟩)
def registerNode_2 : ProgramTree registerCount := .leaf (.continueTo 2)
def registerNode_3 : ProgramTree registerCount := .node 2 registerNode_1 registerNode_2
def registerNode_4 : ProgramTree registerCount := .leaf (.breakTo 1)
def registerNode_5 : ProgramTree registerCount := .node 3 registerNode_3 registerNode_4
def registerNode_6 : ProgramTree registerCount := .node 4 registerNode_0 registerNode_5
def registerNode_7 : ProgramTree registerCount := .node 5 registerNode_6 registerNode_1
def registerNode_8 : ProgramTree registerCount := .leaf (.continueTo 1)
def registerNode_9 : ProgramTree registerCount := .node 2 registerNode_0 registerNode_8
def registerNode_10 : ProgramTree registerCount := .node 5 registerNode_9 registerNode_5
def registerNode_11 : ProgramTree registerCount := .node 10 registerNode_7 registerNode_10
def registerNode_12 : ProgramTree registerCount := .leaf .halt
def registerNode_13 : ProgramTree registerCount := .node 11 registerNode_11 registerNode_12
def registerNode_14 : ProgramTree registerCount := .leaf (.dec ⟨2, by decide⟩)
def registerNode_15 : ProgramTree registerCount := .leaf (.incContinue ⟨7, by decide⟩ 2)
def registerNode_16 : ProgramTree registerCount := .node 2 registerNode_1 registerNode_15
def registerNode_17 : ProgramTree registerCount := .leaf (.dec ⟨7, by decide⟩)
def registerNode_18 : ProgramTree registerCount := .leaf (.incContinue ⟨6, by decide⟩ 1)
def registerNode_19 : ProgramTree registerCount := .node 2 registerNode_17 registerNode_18
def registerNode_20 : ProgramTree registerCount := .node 4 registerNode_16 registerNode_19
def registerNode_21 : ProgramTree registerCount := .leaf (.incContinue ⟨6, by decide⟩ 2)
def registerNode_22 : ProgramTree registerCount := .node 5 registerNode_20 registerNode_21
def registerNode_23 : ProgramTree registerCount := .node 6 registerNode_14 registerNode_22
def registerNode_24 : ProgramTree registerCount := .leaf (.incContinue ⟨2, by decide⟩ 1)
def registerNode_25 : ProgramTree registerCount := .node 2 registerNode_17 registerNode_24
def registerNode_26 : ProgramTree registerCount := .node 8 registerNode_23 registerNode_25
def registerNode_27 : ProgramTree registerCount := .leaf (.incContinue ⟨5, by decide⟩ 1)
def registerNode_28 : ProgramTree registerCount := .node 2 registerNode_1 registerNode_27
def registerNode_29 : ProgramTree registerCount := .node 10 registerNode_26 registerNode_28
def registerNode_30 : ProgramTree registerCount := .node 21 registerNode_13 registerNode_29
def registerNode_31 : ProgramTree registerCount := .leaf (.dec ⟨8, by decide⟩)
def registerNode_32 : ProgramTree registerCount := .node 2 registerNode_31 registerNode_4
def registerNode_33 : ProgramTree registerCount := .leaf (.dec ⟨0, by decide⟩)
/-- ZF171 changes this leaf from incrementing logical register 8 to register 7. -/
def registerNode_34 : ProgramTree registerCount := .leaf (.inc ⟨7, by decide⟩)
def registerNode_35 : ProgramTree registerCount := .node 2 registerNode_34 registerNode_21
def registerNode_36 : ProgramTree registerCount := .node 3 registerNode_33 registerNode_35
def registerNode_37 : ProgramTree registerCount := .leaf (.inc ⟨0, by decide⟩)
def registerNode_38 : ProgramTree registerCount := .leaf (.decCont1 ⟨6, by decide⟩)
def registerNode_39 : ProgramTree registerCount := .node 2 registerNode_37 registerNode_38
def registerNode_40 : ProgramTree registerCount := .node 5 registerNode_36 registerNode_39
def registerNode_41 : ProgramTree registerCount := .node 7 registerNode_32 registerNode_40
def registerNode_42 : ProgramTree registerCount := .node 6 registerNode_31 registerNode_22
def registerNode_43 : ProgramTree registerCount := .leaf (.incContinue ⟨8, by decide⟩ 1)
def registerNode_44 : ProgramTree registerCount := .node 2 registerNode_17 registerNode_43
def registerNode_45 : ProgramTree registerCount := .node 8 registerNode_42 registerNode_44
def registerNode_46 : ProgramTree registerCount := .leaf (.incContinue ⟨3, by decide⟩ 1)
def registerNode_47 : ProgramTree registerCount := .node 2 registerNode_1 registerNode_46
def registerNode_48 : ProgramTree registerCount := .node 10 registerNode_45 registerNode_47
def registerNode_49 : ProgramTree registerCount := .node 17 registerNode_41 registerNode_48
def registerNode_50 : ProgramTree registerCount := .leaf (.dec ⟨3, by decide⟩)
def registerNode_51 : ProgramTree registerCount := .node 2 registerNode_14 registerNode_18
def registerNode_52 : ProgramTree registerCount := .leaf (.inc ⟨1, by decide⟩)
def registerNode_53 : ProgramTree registerCount := .leaf (.dec ⟨1, by decide⟩)
def registerNode_54 : ProgramTree registerCount := .node 2 registerNode_53 registerNode_18
def registerNode_55 : ProgramTree registerCount := .node 4 registerNode_16 registerNode_54
def registerNode_56 : ProgramTree registerCount := .node 5 registerNode_55 registerNode_38
def registerNode_57 : ProgramTree registerCount := .node 6 registerNode_52 registerNode_56
def registerNode_58 : ProgramTree registerCount := .node 8 registerNode_57 registerNode_25
def registerNode_59 : ProgramTree registerCount := .node 10 registerNode_51 registerNode_58
def registerNode_60 : ProgramTree registerCount := .node 2 registerNode_52 registerNode_21
def registerNode_61 : ProgramTree registerCount := .node 3 registerNode_0 registerNode_60
def registerNode_62 : ProgramTree registerCount := .node 5 registerNode_61 registerNode_28
def registerNode_63 : ProgramTree registerCount := .node 15 registerNode_59 registerNode_62
def registerNode_64 : ProgramTree registerCount := .leaf (.dec ⟨4, by decide⟩)
def registerNode_65 : ProgramTree registerCount := .node 3 registerNode_64 registerNode_60
def registerNode_66 : ProgramTree registerCount := .leaf (.incContinue ⟨4, by decide⟩ 1)
def registerNode_67 : ProgramTree registerCount := .node 2 registerNode_1 registerNode_66
def registerNode_68 : ProgramTree registerCount := .node 5 registerNode_65 registerNode_67
def registerNode_69 : ProgramTree registerCount := .node 15 registerNode_59 registerNode_68
def registerNode_70 : ProgramTree registerCount := .node 2 registerNode_52 registerNode_52
def registerNode_71 : ProgramTree registerCount := .node 4 registerNode_70 registerNode_70
def registerNode_72 : ProgramTree registerCount := .leaf (.decCont1 ⟨7, by decide⟩)
def registerNode_73 : ProgramTree registerCount := .node 5 registerNode_71 registerNode_72
def registerNode_74 : ProgramTree registerCount := .node 11 registerNode_57 registerNode_73
def registerNode_75 : ProgramTree registerCount := .node 19 registerNode_26 registerNode_74
def registerNode_76 : ProgramTree registerCount := .node 34 registerNode_69 registerNode_75
def registerNode_77 : ProgramTree registerCount := .node 35 registerNode_76 registerNode_52
def registerNode_78 : ProgramTree registerCount := .node 50 registerNode_63 registerNode_77
def registerNode_79 : ProgramTree registerCount := .node 10 registerNode_45 registerNode_28
def registerNode_80 : ProgramTree registerCount := .node 60 registerNode_78 registerNode_79
def registerNode_81 : ProgramTree registerCount := .node 3 registerNode_50 registerNode_60
def registerNode_82 : ProgramTree registerCount := .node 5 registerNode_81 registerNode_47
def registerNode_83 : ProgramTree registerCount := .node 15 registerNode_59 registerNode_82
def registerNode_84 : ProgramTree registerCount := .node 49 registerNode_83 registerNode_76
def registerNode_85 : ProgramTree registerCount := .node 10 registerNode_45 registerNode_67
def registerNode_86 : ProgramTree registerCount := .node 44 registerNode_85 registerNode_76
def registerNode_87 : ProgramTree registerCount := .node 93 registerNode_84 registerNode_86
def registerNode_88 : ProgramTree registerCount := .node 34 registerNode_83 registerNode_75
def registerNode_89 : ProgramTree registerCount := .node 49 registerNode_69 registerNode_88
def registerNode_90 : ProgramTree registerCount := .node 49 registerNode_63 registerNode_88
def registerNode_91 : ProgramTree registerCount := .node 34 registerNode_63 registerNode_75
def registerNode_92 : ProgramTree registerCount := .node 35 registerNode_91 registerNode_52
def registerNode_93 : ProgramTree registerCount := .node 36 registerNode_92 registerNode_52
def registerNode_94 : ProgramTree registerCount := .node 51 registerNode_69 registerNode_93
def registerNode_95 : ProgramTree registerCount := .node 70 registerNode_75 registerNode_94
def registerNode_96 : ProgramTree registerCount := .node 89 registerNode_75 registerNode_95
def registerNode_97 : ProgramTree registerCount := .node 20 registerNode_52 registerNode_75
def registerNode_98 : ProgramTree registerCount := .node 21 registerNode_52 registerNode_97
def registerNode_99 : ProgramTree registerCount := .node 31 registerNode_59 registerNode_98
def registerNode_100 : ProgramTree registerCount := .node 66 registerNode_92 registerNode_99
def registerNode_101 : ProgramTree registerCount := .node 67 registerNode_52 registerNode_100
def registerNode_102 : ProgramTree registerCount := .node 36 registerNode_52 registerNode_77
def registerNode_103 : ProgramTree registerCount := .node 85 registerNode_90 registerNode_102
def registerNode_104 : ProgramTree registerCount := .node 152 registerNode_101 registerNode_103
def registerNode_105 : ProgramTree registerCount := .node 54 registerNode_88 registerNode_97
def registerNode_106 : ProgramTree registerCount := .node 81 registerNode_83 registerNode_100
def registerNode_107 : ProgramTree registerCount := .node 135 registerNode_105 registerNode_106
def registerNode_108 : ProgramTree registerCount := .node 185 registerNode_78 registerNode_107
def registerNode_109 : ProgramTree registerCount := .node 81 registerNode_69 registerNode_100
def registerNode_110 : ProgramTree registerCount := .node 116 registerNode_92 registerNode_109
def registerNode_111 : ProgramTree registerCount := .node 150 registerNode_76 registerNode_110
def registerNode_112 : ProgramTree registerCount := .node 140 registerNode_96 registerNode_94
def registerNode_113 : ProgramTree registerCount := .node 155 registerNode_83 registerNode_112
def registerNode_114 : ProgramTree registerCount := .node 51 registerNode_83 registerNode_93
def registerNode_115 : ProgramTree registerCount := .node 55 registerNode_98 registerNode_88
def registerNode_116 : ProgramTree registerCount := .node 56 registerNode_115 registerNode_52
def registerNode_117 : ProgramTree registerCount := .node 105 registerNode_84 registerNode_116
def registerNode_118 : ProgramTree registerCount := .node 51 registerNode_90 registerNode_70
def registerNode_119 : ProgramTree registerCount := .node 105 registerNode_89 registerNode_116
def registerNode_120 : ProgramTree registerCount := .node 156 registerNode_118 registerNode_119
def registerNode_121 : ProgramTree registerCount := .node 261 registerNode_117 registerNode_120
def registerNode_122 : ProgramTree registerCount := .node 312 registerNode_114 registerNode_121
def registerNode_123 : ProgramTree registerCount := .node 101 registerNode_99 registerNode_95
def registerNode_124 : ProgramTree registerCount := .node 121 registerNode_123 registerNode_97
def registerNode_125 : ProgramTree registerCount := .node 85 registerNode_75 registerNode_100
def registerNode_126 : ProgramTree registerCount := .node 104 registerNode_125 registerNode_75
def registerNode_127 : ProgramTree registerCount := .node 155 registerNode_114 registerNode_126
def registerNode_128 : ProgramTree registerCount := .node 170 registerNode_83 registerNode_127
def registerNode_129 : ProgramTree registerCount := .node 205 registerNode_128 registerNode_92
def registerNode_130 : ProgramTree registerCount := .node 220 registerNode_83 registerNode_129
def registerNode_131 : ProgramTree registerCount := .node 171 registerNode_83 registerNode_120
def registerNode_132 : ProgramTree registerCount := .node 391 registerNode_130 registerNode_131
def registerNode_133 : ProgramTree registerCount := .node 54 registerNode_75 registerNode_77
def registerNode_134 : ProgramTree registerCount := .node 209 registerNode_133 registerNode_127
def registerNode_135 : ProgramTree registerCount := .node 240 registerNode_99 registerNode_134
def registerNode_136 : ProgramTree registerCount := .node 294 registerNode_133 registerNode_135
def registerNode_137 : ProgramTree registerCount := .node 514 registerNode_130 registerNode_136
def registerNode_138 : ProgramTree registerCount := .node 50 registerNode_75 registerNode_99
def registerNode_139 : ProgramTree registerCount := .leaf (.inc ⟨7, by decide⟩)
def registerNode_140 : ProgramTree registerCount := .node 2 registerNode_139 registerNode_21
def registerNode_141 : ProgramTree registerCount := .node 3 registerNode_50 registerNode_140
def registerNode_142 : ProgramTree registerCount := .node 53 registerNode_138 registerNode_141
def registerNode_143 : ProgramTree registerCount := .leaf (.clrDec ⟨1, by decide⟩)
def registerNode_144 : ProgramTree registerCount := .node 11 registerNode_11 registerNode_143
def registerNode_145 : ProgramTree registerCount := .node 13 registerNode_144 registerNode_19
def registerNode_146 : ProgramTree registerCount := .node 2 registerNode_64 registerNode_27
def registerNode_147 : ProgramTree registerCount := .node 12 registerNode_146 registerNode_11
def registerNode_148 : ProgramTree registerCount := .node 25 registerNode_145 registerNode_147
def registerNode_149 : ProgramTree registerCount := .node 78 registerNode_142 registerNode_148
def registerNode_150 : ProgramTree registerCount := .node 132 registerNode_105 registerNode_149
def registerNode_151 : ProgramTree registerCount := .node 646 registerNode_137 registerNode_150
def registerNode_152 : ProgramTree registerCount := .node 1037 registerNode_132 registerNode_151
def registerNode_153 : ProgramTree registerCount := .node 1158 registerNode_124 registerNode_152
def registerNode_154 : ProgramTree registerCount := .node 1470 registerNode_122 registerNode_153
def registerNode_155 : ProgramTree registerCount := .node 1524 registerNode_105 registerNode_154
def registerNode_156 : ProgramTree registerCount := .node 1679 registerNode_113 registerNode_155
def registerNode_157 : ProgramTree registerCount := .node 1829 registerNode_111 registerNode_156
def registerNode_158 : ProgramTree registerCount := .node 2014 registerNode_108 registerNode_157
def registerNode_159 : ProgramTree registerCount := .node 2166 registerNode_104 registerNode_158
def registerNode_160 : ProgramTree registerCount := .node 2255 registerNode_96 registerNode_159
def registerNode_161 : ProgramTree registerCount := .node 2304 registerNode_90 registerNode_160
def registerNode_162 : ProgramTree registerCount := .node 2353 registerNode_89 registerNode_161
def registerNode_163 : ProgramTree registerCount := .node 2446 registerNode_87 registerNode_162
def registerNode_164 : ProgramTree registerCount := .node 2506 registerNode_80 registerNode_163
def registerNode_165 : ProgramTree registerCount := .node 2507 registerNode_50 registerNode_164
def registerNode_166 : ProgramTree registerCount := .node 25 registerNode_11 registerNode_69
def registerNode_167 : ProgramTree registerCount := .node 27 registerNode_54 registerNode_166
def registerNode_168 : ProgramTree registerCount := .node 71 registerNode_86 registerNode_167
def registerNode_169 : ProgramTree registerCount := .node 2578 registerNode_165 registerNode_168
def registerNode_170 : ProgramTree registerCount := .leaf (.continueTo 3)
def registerNode_171 : ProgramTree registerCount := .node 2579 registerNode_169 registerNode_170
def registerNode_172 : ProgramTree registerCount := .node 2580 registerNode_50 registerNode_171
def registerNode_173 : ProgramTree registerCount := .node 7 registerNode_54 registerNode_62
def registerNode_174 : ProgramTree registerCount := .node 2587 registerNode_172 registerNode_173
def registerNode_175 : ProgramTree registerCount := .node 2604 registerNode_49 registerNode_174
def registerNode_176 : ProgramTree registerCount := .node 2605 registerNode_175 registerNode_21
def registerNode_177 : ProgramTree registerCount := .node 2626 registerNode_30 registerNode_176

def registerDAG : ProgramTree registerCount := registerNode_177

abbrev registerProgramSize : ℕ := 2626

theorem registerDAG_size : registerDAG.size = registerProgramSize := by decide +kernel
theorem registerDAG_wellFormed : registerDAG.wellFormed = true := by decide +kernel

def physicalRegister (r : Fin registerCount) : Fin registerCount :=
  match r with
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩
  | ⟨8, _⟩ => ⟨3, by decide⟩

def logicalRegister (r : Fin registerCount) : Fin registerCount :=
  match r with
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩

theorem registerPermutation_left_inv :
    (List.finRange registerCount).all (fun r => decide (logicalRegister (physicalRegister r) = r)) =
      true := by decide +kernel
theorem registerPermutation_right_inv :
    (List.finRange registerCount).all (fun r => decide (physicalRegister (logicalRegister r) = r)) =
      true := by decide +kernel

def nativeLogicalRegisterProgram : Program (Fin registerCount) (Fin registerProgramSize) :=
  fun pc => registerDAG.programWithFallback id (fun _ => .halt) (pc.cast registerDAG_size.symm)

def nativePhysicalRegisterProgram : Program (Fin registerCount) (Fin registerProgramSize) :=
  fun pc => registerDAG.programWithFallback physicalRegister (fun _ => .halt) (pc.cast registerDAG_size.symm)

def nativeInlineRegisterProgram : Program (Fin registerCount) (Fin registerProgramSize) :=
  fun pc => registerDAG.inlineWithFallback physicalRegister (fun _ => .halt) (pc.cast registerDAG_size.symm)

def registerSitePath (pc : Fin registerProgramSize) : List Bool :=
  (registerDAG.sitePath? pc.val).getD []

def liveRegisterSite (_pc : Fin registerProgramSize) : Bool :=
  true

end ZF171.VM.TreeData
