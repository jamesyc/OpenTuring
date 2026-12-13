/- Adapted from ZF171 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see LICENSE.
The original logical subtree names are retained to make the proof adaptation auditable.
-/
module
public import Berkeley_279.Machine.NormalizedGraph
public import OpenTuring.RegisterMachine.Tree.Navigation
@[expose] public section
namespace Berkeley_279.Search.TreeData
open OpenTuring.RegisterMachine
abbrev registerCount : Nat := 9

abbrev registerNode_0 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node0
abbrev registerNode_1 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node1
abbrev registerNode_2 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node2
abbrev registerNode_3 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node3
abbrev registerNode_4 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node4
abbrev registerNode_5 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node5
abbrev registerNode_6 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node6
abbrev registerNode_7 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node7
abbrev registerNode_8 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node8
abbrev registerNode_9 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node9
abbrev registerNode_10 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node10
abbrev registerNode_11 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node11
abbrev registerNode_12 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node12
abbrev registerNode_13 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node13
abbrev registerNode_14 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node14
abbrev registerNode_15 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node15
abbrev registerNode_16 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node16
abbrev registerNode_17 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node17
abbrev registerNode_18 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node18
abbrev registerNode_19 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node19
abbrev registerNode_20 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node20
abbrev registerNode_21 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node21
abbrev registerNode_22 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node22
abbrev registerNode_23 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node23
abbrev registerNode_24 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node24
abbrev registerNode_25 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node25
abbrev registerNode_26 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node26
abbrev registerNode_27 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node27
abbrev registerNode_28 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node28
abbrev registerNode_29 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node29
abbrev registerNode_30 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node30
abbrev registerNode_31 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node31
abbrev registerNode_32 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node32
abbrev registerNode_33 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node33
abbrev registerNode_34 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node34
abbrev registerNode_35 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node35
abbrev registerNode_36 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node36
abbrev registerNode_37 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node37
abbrev registerNode_38 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node38
abbrev registerNode_39 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node39
abbrev registerNode_40 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node40
abbrev registerNode_41 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node41
abbrev registerNode_42 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node42
abbrev registerNode_43 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node43
abbrev registerNode_44 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node44
abbrev registerNode_45 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node45
abbrev registerNode_46 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node46
abbrev registerNode_47 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node47
abbrev registerNode_48 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node48
abbrev registerNode_49 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node49
abbrev registerNode_50 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node50
abbrev registerNode_51 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node51
abbrev registerNode_52 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node52
abbrev registerNode_53 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node53
abbrev registerNode_54 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node54
abbrev registerNode_55 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node55
abbrev registerNode_56 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node56
abbrev registerNode_57 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node57
abbrev registerNode_58 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node58
abbrev registerNode_59 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node59
abbrev registerNode_60 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node177
abbrev registerNode_61 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node178
abbrev registerNode_62 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node179
abbrev registerNode_63 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node180
abbrev registerNode_64 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node181
abbrev registerNode_65 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node182
abbrev registerNode_66 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node183
abbrev registerNode_67 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node184
abbrev registerNode_68 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node185
abbrev registerNode_69 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node186
abbrev registerNode_70 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node60
abbrev registerNode_71 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node63
abbrev registerNode_72 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node64
abbrev registerNode_73 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node65
abbrev registerNode_74 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node66
abbrev registerNode_75 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node67
abbrev registerNode_76 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node187
abbrev registerNode_77 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node188
abbrev registerNode_78 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node189
abbrev registerNode_79 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node190
abbrev registerNode_80 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node191
abbrev registerNode_81 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node192
abbrev registerNode_82 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node193
abbrev registerNode_83 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node194
abbrev registerNode_84 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node195
abbrev registerNode_85 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node196
abbrev registerNode_86 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node197
abbrev registerNode_87 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node198
abbrev registerNode_88 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node199
abbrev registerNode_89 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node200
abbrev registerNode_90 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node201
abbrev registerNode_91 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node202
abbrev registerNode_92 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node203
abbrev registerNode_93 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node204
abbrev registerNode_94 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node205
abbrev registerNode_95 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node206
abbrev registerNode_96 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node207
abbrev registerNode_97 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node75
abbrev registerNode_98 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node76
abbrev registerNode_99 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node77
abbrev registerNode_100 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node208
abbrev registerNode_101 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node209
abbrev registerNode_102 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node210
abbrev registerNode_103 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node211
abbrev registerNode_104 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node212
abbrev registerNode_105 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node213
abbrev registerNode_106 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node214
abbrev registerNode_107 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node215
abbrev registerNode_108 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node216
abbrev registerNode_109 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node217
abbrev registerNode_110 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node218
abbrev registerNode_111 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node219
abbrev registerNode_112 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node220
abbrev registerNode_113 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node221
abbrev registerNode_114 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node222
abbrev registerNode_115 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node223
abbrev registerNode_116 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node224
abbrev registerNode_117 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node225
abbrev registerNode_118 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node226
abbrev registerNode_119 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node227
abbrev registerNode_120 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node228
abbrev registerNode_121 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node229
abbrev registerNode_122 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node230
abbrev registerNode_123 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node231
abbrev registerNode_124 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node232
abbrev registerNode_125 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node233
abbrev registerNode_126 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node234
abbrev registerNode_127 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node235
abbrev registerNode_128 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node236
abbrev registerNode_129 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node237
abbrev registerNode_130 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node238
abbrev registerNode_131 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node239
abbrev registerNode_132 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node240
abbrev registerNode_133 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node241
abbrev registerNode_134 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node242
abbrev registerNode_135 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node243
abbrev registerNode_136 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node244
abbrev registerNode_137 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node245
abbrev registerNode_138 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node246
abbrev registerNode_139 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node34
abbrev registerNode_140 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node35
abbrev registerNode_141 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node247
abbrev registerNode_142 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node248
abbrev registerNode_143 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node249
abbrev registerNode_144 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node250
abbrev registerNode_145 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node251
abbrev registerNode_146 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node252
abbrev registerNode_147 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node253
abbrev registerNode_148 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node254
abbrev registerNode_149 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node255
abbrev registerNode_150 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node256
abbrev registerNode_151 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node257
abbrev registerNode_152 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node258
abbrev registerNode_153 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node259
abbrev registerNode_154 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node260
abbrev registerNode_155 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node261
abbrev registerNode_156 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node262
abbrev registerNode_157 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node263
abbrev registerNode_158 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node264
abbrev registerNode_159 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node265
abbrev registerNode_160 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node266
abbrev registerNode_161 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node267
abbrev registerNode_162 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node268
abbrev registerNode_163 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node269
abbrev registerNode_164 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node270
abbrev registerNode_165 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node272
abbrev registerNode_166 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node273
abbrev registerNode_167 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node274
abbrev registerNode_168 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node275
abbrev registerNode_169 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node276
abbrev registerNode_170 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node277
abbrev registerNode_171 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node278
abbrev registerNode_172 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node279
abbrev registerNode_173 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node280
abbrev registerNode_174 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node281
abbrev registerNode_175 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node282
abbrev registerNode_176 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node283
abbrev registerNode_177 := ProgramTree.normalizeNop Berkeley_279.Native.Decoder.node284
abbrev registerDAG := Berkeley_279.Native.Decoder.normalizedGraph

/-- The normalized register program, independent of the carrier used to interpret it. -/
abbrev registerProgram : Program (Fin registerCount) (Fin registerDAG.size) :=
  registerDAG.programWithFallback id (fun _ => .halt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem registerDAG_wellFormed : registerDAG.wellFormed = true := Berkeley_279.Native.Decoder.normalizedGraph_wellFormed
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem registerDAG_depths : registerDAG.requiredDepths = (0, 0) := Berkeley_279.Native.Decoder.normalizedGraph_depths
end Berkeley_279.Search.TreeData
