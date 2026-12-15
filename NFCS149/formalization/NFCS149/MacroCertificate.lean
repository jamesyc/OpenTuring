module

public import NFCS149.RegisterMacros

/-! Each outer macro shape certifies its entire instruction block. Only
standalone control sites need separate checks. Startup accesses a few inner
sites directly; these facts are projections, not fresh certificate runs. -/
@[expose] public section
namespace NFCS149.MacroCertificate
open OpenTuring.RegisterMachine
open NFCS149.RegisterProgram NFCS149.RegisterMacros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem move_3002 : MoveAt 3002 0 6 8 := by decide +kernel
theorem cold_move_3002 : MoveAt 3002 0 6 8 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using move_3002
theorem pair_10001 : PairAt 10001 6 false 8 := by decide +kernel
theorem unpair_8 : UnpairAt 8 7 16 := by decide +kernel
theorem move_16 : MoveAt 16 5 2 18 := by decide +kernel
theorem unpair_18 : UnpairAt 18 7 26 := by decide +kernel
theorem move_26 : MoveAt 26 5 3 28 := by decide +kernel
theorem push_1909 : PushAt 1909 (some 3) 1925 := by decide +kernel
theorem cold_push_1909 : PushAt 1909 (some 3) 1925 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using push_1909
theorem star_1925 : StarAt 1925 1944 := by decide +kernel
theorem cold_star_1925 : StarAt 1925 1944 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using star_1925
theorem push_2000 : PushAt 2000 none 2011 := by decide +kernel
theorem push_2011 : PushAt 2011 (some 4) 2027 := by decide +kernel
theorem cold_push_2011 : PushAt 2011 (some 4) 2027 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using push_2011
theorem star_2027 : StarAt 2027 2045 := by decide +kernel
theorem cold_star_2027 : StarAt 2027 2045 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using star_2027
theorem unpair_1978 : UnpairAt 1978 6 1986 := by decide +kernel
theorem cold_unpair_1978 : UnpairAt 1978 6 1986 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using unpair_1978
theorem move_1986 : MoveAt 1986 5 4 0 := by decide +kernel
theorem cold_move_1986 : MoveAt 1986 5 4 0 beforeWordProgram := by
  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,
    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,
    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using move_1986

theorem instruction_0 : program (label 0) = .decNZ 6 (label 2) (label 1) := by decide +kernel
theorem cold_instruction_0 : beforeWordProgram (label 0) = .decNZ 6 (label 2) (label 1) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_0
theorem instruction_1 : program (label 1) = .inc 0 (label 3002) := by decide +kernel
theorem cold_instruction_1 : beforeWordProgram (label 1) = .inc 0 (label 3002) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_1
theorem instruction_2 : program (label 2) = .decNZ 1 (label 3) (label 2) := by decide +kernel
theorem instruction_3 : program (label 3) = .inc 1 (label 4) := by decide +kernel
theorem instruction_4 : program (label 4) = .decNZ 4 (label 10001) (label 5) := by decide +kernel
theorem instruction_5 : program (label 5) = .inc 7 (label 3) := by decide +kernel
theorem instruction_8 : program (label 8) = .decNZ 7 (label 14) (label 9) := unpair_8.1
theorem instruction_9 : program (label 9) = .decNZ 5 (label 11) (label 10) := unpair_8.2.1
theorem instruction_11 : program (label 11) = .decNZ 0 (label 13) (label 12) := unpair_8.2.2.2.1
theorem instruction_13 : program (label 13) = .inc 5 (label 8) := unpair_8.2.2.2.2.2.1
theorem instruction_14 : program (label 14) = .decNZ 0 (label 16) (label 15) := unpair_8.2.2.2.2.2.2.1
theorem instruction_16 : program (label 16) = .decNZ 5 (label 18) (label 17) := move_16.1
theorem instruction_17 : program (label 17) = .inc 2 (label 16) := move_16.2
theorem instruction_28 : program (label 28) = .decNZ 2 (label 1971) (label 29) := by decide +kernel
theorem instruction_29 : program (label 29) = .decNZ 2 (label 1909) (label 2000) := by decide +kernel
theorem cold_instruction_29 : beforeWordProgram (label 29) = .decNZ 2 (label 1909) (label 2000) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_29
theorem instruction_1800 : program (label 1800) = .inc 4 (label 30000) := by decide +kernel
theorem cold_instruction_1800 : beforeWordProgram (label 1800) = .inc 4 (label 30000) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_1800
theorem instruction_1943 : program (label 1943) = .decNZ 1 (label 1951) (label 1944) := by decide +kernel
theorem cold_instruction_1943 : beforeWordProgram (label 1943) = .decNZ 1 (label 1951) (label 1944) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1943
theorem instruction_1944 : program (label 1944) = .decNZ 4 (label 1946) (label 1943) := by decide +kernel
theorem cold_instruction_1944 : beforeWordProgram (label 1944) = .decNZ 4 (label 1946) (label 1943) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1944
theorem instruction_1946 : program (label 1946) = .decNZ 3 (label 1948) (label 1947) := by decide +kernel
theorem cold_instruction_1946 : beforeWordProgram (label 1946) = .decNZ 3 (label 1948) (label 1947) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1946
theorem instruction_1947 : program (label 1947) = .inc 1 (label 4000) := by decide +kernel
theorem cold_instruction_1947 : beforeWordProgram (label 1947) = .inc 1 (label 4000) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_1947
theorem instruction_1948 : program (label 1948) = .decNZ 1 (label 1951) (label 1944) := by decide +kernel
theorem cold_instruction_1948 : beforeWordProgram (label 1948) = .decNZ 1 (label 1951) (label 1944) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1948
theorem instruction_1949 : program (label 1949) = .decNZ 4 (label 1971) (label 29) := by decide +kernel
theorem cold_instruction_1949 : beforeWordProgram (label 1949) = .decNZ 4 (label 1971) (label 29) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1949
theorem instruction_1951 : program (label 1951) = .decNZ 3 (label 1949) (label 1952) := by decide +kernel
theorem cold_instruction_1951 : beforeWordProgram (label 1951) = .decNZ 3 (label 1949) (label 1952) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1951
theorem instruction_1952 : program (label 1952) = .inc 1 (label 1951) := by decide +kernel
theorem cold_instruction_1952 : beforeWordProgram (label 1952) = .inc 1 (label 1951) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_1952
theorem instruction_1971 : program (label 1971) = .decNZ 4 (label 1977) (label 1972) := by decide +kernel
theorem cold_instruction_1971 : beforeWordProgram (label 1971) = .decNZ 4 (label 1977) (label 1972) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1971
theorem instruction_1972 : program (label 1972) = .decNZ 4 (label 1977) (label 1973) := by decide +kernel
theorem instruction_1973 : program (label 1973) = .decNZ 4 (label 1976) (label 1977) := by decide +kernel
theorem instruction_1976 : program (label 1976) = .halt := by decide +kernel
theorem instruction_1977 : program (label 1977) = .decNZ 4 (label 1978) (label 1977) := by decide +kernel
theorem cold_instruction_1977 : beforeWordProgram (label 1977) = .decNZ 4 (label 1978) (label 1977) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_1977
theorem instruction_2011 : program (label 2011) = .decNZ 6 (label 2013) (label 2012) := push_2011.1.1
theorem instruction_2045 : program (label 2045) = .inc 1 (label 1800) := by decide +kernel
theorem cold_instruction_2045 : beforeWordProgram (label 2045) = .inc 1 (label 1800) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_2045
theorem instruction_3000 : program (label 3000) = .decNZ 2 (label 1909) (label 1800) := by decide +kernel
theorem cold_instruction_3000 : beforeWordProgram (label 3000) = .decNZ 2 (label 1909) (label 1800) :=
  (beforeWord_dec _ _ _ _ (by decide)).mpr instruction_3000
theorem instruction_4000 : program (label 4000) = .inc 1 (label 1946) := by decide +kernel
theorem cold_instruction_4000 : beforeWordProgram (label 4000) = .inc 1 (label 1946) :=
  (beforeWord_inc _ _ _ (by decide)).mpr instruction_4000

theorem coldEntry_eq : coldEntry = label 2011 := by decide +kernel
theorem terminal_eq : terminal = label 1976 := by decide +kernel

end NFCS149.MacroCertificate
