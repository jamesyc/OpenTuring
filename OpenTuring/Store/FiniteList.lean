module
public import OpenTuring.Store
@[expose] public section

namespace OpenTuring.Store

variable {count : Nat}

/-- Read registers from right to left. Missing registers on the left use the caller-selected fallback value. -/
def ofList {V : Type u} (fallback : V) (allRegisters : List V) : Store V (Fin count) :=
  fun r => if r.val < allRegisters.length then allRegisters[allRegisters.length - (r.val + 1)]?.getD fallback else fallback

theorem ofList_of_length {V : Type u} (fallback : V) (rs : List V) (len : count ≤ rs.length) (r : Fin count) :
    ofList fallback rs r = rs[rs.length - (r.val + 1)]?.getD fallback :=
  ite_eq_left (Nat.lt_of_lt_of_le r.isLt len)

theorem ofList_set {V : Type u} (fallback : V) (rs : List V) (hLen : count ≤ rs.length) (p : Fin count) (value : V) :
    ofList fallback (rs.set (rs.length - (p.val + 1)) value) = (ofList fallback rs).set p value := by
  funext r
  rw [ofList_of_length fallback _ (by simpa using hLen)]
  simp only [List.length_set, Store.set, ofList_of_length fallback _ hLen]
  by_cases eq : r = p
  · subst r
    have idx : rs.length - (p.val + 1) < rs.length := by have h := p.isLt; omega
    simp only [List.getElem?_set_self idx, Option.getD_some, ↓reduceIte]
  · have different : rs.length - (r.val + 1) ≠ rs.length - (p.val + 1) := by
      intro same
      apply eq
      apply Fin.ext
      have hr := r.isLt
      have hp := p.isLt
      omega
    simp only [eq, ↓reduceIte, List.getElem?_set_ne different.symm]

/-- The rightmost physical register represents logical register zero. -/
def toList {V : Type u} (s : (Store V (Fin count))) : List V := (List.ofFn s).reverse

@[simp] theorem length_toList {V : Type u} (s : (Store V (Fin count))) : s.toList.length = count := by
  simp [Store.toList]

theorem toList_ofList {V : Type u} (fallback : V) (file : List V) (length : count ≤ file.length) :
    (ofList (count := count) fallback file).toList = file.drop (file.length-count) := by
  apply List.ext_getElem
  · simp only [Store.length_toList,List.length_drop]; omega
  · intro i h₁ h₂
    have small : i < count := by simpa only [Store.length_toList] using h₁
    unfold Store.toList at h₁ ⊢
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_drop]
    simp only [ofList_of_length fallback _ length,List.length_ofFn]
    have index : file.length-(count-1-i+1) = file.length-count+i := by omega
    rw [index,List.getElem?_eq_getElem (by rw [List.length_drop] at h₂; omega),Option.getD_some]

theorem ofList_toList {V : Type u} (fallback : V) (stem : List V) (s : (Store V (Fin count))) :
    ofList fallback (stem ++ s.toList) = s := by
  funext r
  have index : (stem ++ s.toList).length-(r.val+1) = stem.length+(count-1-r.val) := by
    simp only [List.length_append,Store.length_toList]
    have small := r.isLt
    omega
  rw [ofList_of_length fallback _ (by simp [Store.length_toList]) r,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by rw [Store.length_toList]; have small := r.isLt; omega)]
  simp only [Option.getD_some,Store.toList,List.getElem_reverse,List.getElem_ofFn,List.length_ofFn]
  congr 1
  apply Fin.ext
  change count-1-(count-1-r.val) = r.val
  have small := r.isLt
  omega

end OpenTuring.Store
