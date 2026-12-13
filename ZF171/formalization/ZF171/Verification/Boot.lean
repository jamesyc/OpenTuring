module

public import ZF171.Verification.Model

@[expose] public section

namespace ZF171.Verification

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine

private def point_256 : ZConfig 171 :=
  ⟨some 32, -4, ⟨[true, true, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, true, false], true, [true, true, true, false]⟩⟩

private theorem segment_256 : candidate.zsteps 256 ZConfig.init = point_256 := by
  decide +kernel

private def point_512 : ZConfig 171 :=
  ⟨some 32, -4, ⟨[true, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, true, false, true, true, true, false, false, false, false, true, false, true], true, [true, true, true, false]⟩⟩

private theorem segment_512 : candidate.zsteps 256 point_256 = point_512 := by
  decide +kernel

private def point_768 : ZConfig 171 :=
  ⟨some 30, -20, ⟨[true, false, false, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, true], true, [false, false, true, true, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_768 : candidate.zsteps 256 point_512 = point_768 := by
  decide +kernel

private def point_1024 : ZConfig 171 :=
  ⟨some 167, 0, ⟨[true, true, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, true, false, false, true], false, []⟩⟩

private theorem segment_1024 : candidate.zsteps 256 point_768 = point_1024 := by
  decide +kernel

private def point_1280 : ZConfig 171 :=
  ⟨some 159, -8, ⟨[true, false, false, false, true, false, false, true, true, false, false, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, false, true, false, true], false, [false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_1280 : candidate.zsteps 256 point_1024 = point_1280 := by
  decide +kernel

private def point_1536 : ZConfig 171 :=
  ⟨some 159, -12, ⟨[true, false, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true], false, [false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_1536 : candidate.zsteps 256 point_1280 = point_1536 := by
  decide +kernel

private def point_1792 : ZConfig 171 :=
  ⟨some 3, -40, ⟨[true, false, true, false, true, false, true, false, true, true, false, true], true, [false, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_1792 : candidate.zsteps 256 point_1536 = point_1792 := by
  decide +kernel

private def point_2048 : ZConfig 171 :=
  ⟨some 161, -2, ⟨[true, true, true, true, false, false, true, false, false, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], true, [true, false]⟩⟩

private theorem segment_2048 : candidate.zsteps 256 point_1792 = point_2048 := by
  decide +kernel

private def point_2304 : ZConfig 171 :=
  ⟨some 3, -42, ⟨[true, false, true, false, true, false, true, false, true, false, true, false, true, true], true, [true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_2304 : candidate.zsteps 256 point_2048 = point_2304 := by
  decide +kernel

private def point_2560 : ZConfig 171 :=
  ⟨some 9, -28, ⟨[true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_2560 : candidate.zsteps 256 point_2304 = point_2560 := by
  decide +kernel

private def point_2816 : ZConfig 171 :=
  ⟨some 4, -44, ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true], true, [true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_2816 : candidate.zsteps 256 point_2560 = point_2816 := by
  decide +kernel

private def point_3072 : ZConfig 171 :=
  ⟨some 16, -28, ⟨[true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_3072 : candidate.zsteps 256 point_2816 = point_3072 := by
  decide +kernel

private def point_3328 : ZConfig 171 :=
  ⟨some 5, -48, ⟨[false, true, false, true, false, true, false, true, false, true, false, true, true, false, true], false, [true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_3328 : candidate.zsteps 256 point_3072 = point_3328 := by
  decide +kernel

private def point_3584 : ZConfig 171 :=
  ⟨some 5, -36, ⟨[false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true], true, [false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_3584 : candidate.zsteps 256 point_3328 = point_3584 := by
  decide +kernel

private def point_3840 : ZConfig 171 :=
  ⟨some 167, -2, ⟨[true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true], true, [true, false]⟩⟩

private theorem segment_3840 : candidate.zsteps 256 point_3584 = point_3840 := by
  decide +kernel

private def point_4096 : ZConfig 171 :=
  ⟨some 7, -52, ⟨[true, true, false, true, false, true, false, true, false, true, false, true, false, true, true], false, [true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_4096 : candidate.zsteps 256 point_3840 = point_4096 := by
  decide +kernel

private def point_4352 : ZConfig 171 :=
  ⟨some 4, -62, ⟨[false, false, true, false, true, false, true, true, true], true, [false, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_4352 : candidate.zsteps 256 point_4096 = point_4352 := by
  decide +kernel

private def point_4608 : ZConfig 171 :=
  ⟨some 28, -24, ⟨[true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true], true, [true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_4608 : candidate.zsteps 256 point_4352 = point_4608 := by
  decide +kernel

private def point_4864 : ZConfig 171 :=
  ⟨some 32, -4, ⟨[true, true, false, false, true, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true], true, [true, true, true, false]⟩⟩

private theorem segment_4864 : candidate.zsteps 256 point_4608 = point_4864 := by
  decide +kernel

private def point_5120 : ZConfig 171 :=
  ⟨some 26, -32, ⟨[true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_5120 : candidate.zsteps 256 point_4864 = point_5120 := by
  decide +kernel

private def point_5376 : ZConfig 171 :=
  ⟨some 11, -60, ⟨[false, true, false, true, false, true, false, true, false, true, true, false, true], true, [true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_5376 : candidate.zsteps 256 point_5120 = point_5376 := by
  decide +kernel

private def point_5632 : ZConfig 171 :=
  ⟨some 6, -70, ⟨[true, true, true, false, true, false], false, [true, false, true, false, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_5632 : candidate.zsteps 256 point_5376 = point_5632 := by
  decide +kernel

private def point_5888 : ZConfig 171 :=
  ⟨some 3, -52, ⟨[true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, true], true, [true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_5888 : candidate.zsteps 256 point_5632 = point_5888 := by
  decide +kernel

private def point_6144 : ZConfig 171 :=
  ⟨some 27, -32, ⟨[true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_6144 : candidate.zsteps 256 point_5888 = point_6144 := by
  decide +kernel

private def point_6400 : ZConfig 171 :=
  ⟨some 167, -4, ⟨[true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true], true, [true, true, true, false]⟩⟩

private theorem segment_6400 : candidate.zsteps 256 point_6144 = point_6400 := by
  decide +kernel

private def point_6656 : ZConfig 171 :=
  ⟨some 32, -4, ⟨[true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], true, [true, true, true, false]⟩⟩

private theorem segment_6656 : candidate.zsteps 256 point_6400 = point_6656 := by
  decide +kernel

private def point_6912 : ZConfig 171 :=
  ⟨some 23, -50, ⟨[true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false], true, [true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_6912 : candidate.zsteps 256 point_6656 = point_6912 := by
  decide +kernel

private def point_7168 : ZConfig 171 :=
  ⟨some 28, -36, ⟨[true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_7168 : candidate.zsteps 256 point_6912 = point_7168 := by
  decide +kernel

/-- Complete zipper configuration reached at the end of the boot trace. -/
def bootPoint : ZConfig 171 :=
  ⟨some 106, -8, ⟨[false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false], true, [false, true, true, true, true, true, true, false]⟩⟩

private theorem segment_7358 : candidate.zsteps 190 point_7168 = bootPoint := by
  decide +kernel

private theorem join {n k : Nat} {x y z : ZConfig 171}
    (a : candidate.zsteps n x = y) (b : candidate.zsteps k y = z) :
    candidate.zsteps (n + k) x = z := by rw [TM.zsteps_add, a, b]

/-- The exact table reaches the nine-register frame at site 12 after 7,358 raw transitions. -/
theorem boot_zsteps : candidate.zsteps 7358 ZConfig.init = bootPoint := by
  have prefix_256 := segment_256
  have prefix_512 := join prefix_256 segment_512
  have prefix_768 := join prefix_512 segment_768
  have prefix_1024 := join prefix_768 segment_1024
  have prefix_1280 := join prefix_1024 segment_1280
  have prefix_1536 := join prefix_1280 segment_1536
  have prefix_1792 := join prefix_1536 segment_1792
  have prefix_2048 := join prefix_1792 segment_2048
  have prefix_2304 := join prefix_2048 segment_2304
  have prefix_2560 := join prefix_2304 segment_2560
  have prefix_2816 := join prefix_2560 segment_2816
  have prefix_3072 := join prefix_2816 segment_3072
  have prefix_3328 := join prefix_3072 segment_3328
  have prefix_3584 := join prefix_3328 segment_3584
  have prefix_3840 := join prefix_3584 segment_3840
  have prefix_4096 := join prefix_3840 segment_4096
  have prefix_4352 := join prefix_4096 segment_4352
  have prefix_4608 := join prefix_4352 segment_4608
  have prefix_4864 := join prefix_4608 segment_4864
  have prefix_5120 := join prefix_4864 segment_5120
  have prefix_5376 := join prefix_5120 segment_5376
  have prefix_5632 := join prefix_5376 segment_5632
  have prefix_5888 := join prefix_5632 segment_5888
  have prefix_6144 := join prefix_5888 segment_6144
  have prefix_6400 := join prefix_6144 segment_6400
  have prefix_6656 := join prefix_6400 segment_6656
  have prefix_6912 := join prefix_6656 segment_6912
  have prefix_7168 := join prefix_6912 segment_7168
  have prefix_7358 := join prefix_7168 segment_7358
  exact prefix_7358

/-- Absolute-tape form of the verified nine-register boot sequence. -/
theorem boot_exact : candidate.steps 7358 Config.init = bootFrame.toConfig := by
  have frame : bootPoint.toConfig = bootFrame.toConfig :=
    (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)
  calc
    candidate.steps 7358 Config.init =
        candidate.steps 7358 (ZConfig.init (N := 171)).toConfig :=
      congrArg (candidate.steps 7358) ZConfig.init_toConfig.symm
    _ = (candidate.zsteps 7358 ZConfig.init).toConfig :=
      (TM.zsteps_toConfig candidate 7358 ZConfig.init).symm
    _ = bootPoint.toConfig := congrArg ZConfig.toConfig boot_zsteps
    _ = bootFrame.toConfig := frame
end ZF171.Verification
