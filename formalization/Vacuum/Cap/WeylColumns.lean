module

public import Vacuum.Cap.NullTransport

/-!
# The three real two-forms of an observed Weyl tensor

The columns are taken with respect to the actual orthonormal frame.
The comparison endomorphisms are transferred by the frame isometry
and then subtracted, including for distinct points of the two charts.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Observer

open Geometry Spin

def basis (E : Tetrad) (x : Vec) : Slot → Vec :=
  ![(1/2:ℝ) • (E 0 x + E 1 x),(1/2:ℝ) • (E 1 x - E 0 x),E 2 x,E 3 x]

def fields (M : Lorentz) (E : Tetrad) (x : Vec) (j : Fin 3) :=
  M.curvatureEnd x (basis E x 0) (basis E x j.succ)

def difference (M N : Lorentz) (E F : Tetrad) (x y : Vec) (j : Fin 3) :=
  fields M E x j - pull M N E F x y (fields N F y j)

variable {M N : Lorentz} {E F : Tetrad} {x y : Vec}
    (h : NullAt M E x) (g : NullAt N F y)

include h

theorem gram (i j : Slot) :
    M.g x (basis E x i) (basis E x j) = if i = j then sign i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [basis,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,h.gram,normalGram,sign] <;>
    norm_num

theorem skew (j : Fin 3) : M.Skew x (fields M E x j) :=
  M.curvatureEnd_skew h.inside _ _

theorem from_blades (j : Fin 3) (i : Blade) :
    slots M E x (fields M E x j) i =
      ![blade (components M E x) i 0 / 2,
        (blade (components M E x) i 1 + blade (components M E x) i 3)/2,
        (blade (components M E x) i 2 + blade (components M E x) i 4)/2] j := by
  let a := E (fstSlot i) x
  let b := E (sndSlot i) x
  let C := M.curvatureEnd x a b
  have hc : M.Skew x C := M.curvatureEnd_skew h.inside _ _
  have hh (u v : Vec) : M.rm x a b u v = M.form x C u v := by
    rw [M.rm_exchange h.inside]
    exact (M.curvatureEnd_form h.inside _ _ _ _).symm
  have he (l : Blade) : blade (components M E x) i l =
      M.form x C (E (fstSlot l) x) (E (sndSlot l) x) := hh _ _
  have hp (u v : Vec) : M.g x (C u) v = -M.g x (C v) u := hc.flip h.inside _ _
  change M.form x (fields M E x j) a b = _
  rw [fields,M.curvatureEnd_form h.inside,hh]
  fin_cases j <;> simp [basis,he,Lorentz.form,map_add,map_sub,map_smul,add_apply,
    smul_apply,fstSlot,sndSlot,hc.diag h.inside,hp (E 1 x) (E 0 x)] <;> ring

theorem columns (hm : M.IsVacuum) (j : Fin 3) :
    slots M E x (fields M E x j) = column (W M E x) j := by
  ext i
  rw [from_blades h,(h.weyl hm).blade_table]
  rfl

omit h in
theorem table_sub (P Q : Pack) (i j : Blade) :
    table (P-Q) i j = table P i j - table Q i j := by
  fin_cases i <;> fin_cases j <;> simp [table] <;> ring

omit h in
theorem column_sub (P Q : Pack) (j : Fin 3) (i : Blade) :
    column (P-Q) j i = column P j i - column Q j i := by
  fin_cases j <;> simp [column,table_sub] <;> ring

include g

theorem difference_skew (j : Fin 3) : M.Skew x (difference M N E F x y j) := by
  intro u v
  simp only [difference,sub_apply,map_sub]
  linear_combination (skew h j u v) - (pull_skew h g (skew g j) u v)

theorem difference_columns (hm : M.IsVacuum) (hn : N.IsVacuum) (j : Fin 3) :
    slots M E x (difference M N E F x y j) = column (W M E x - W N F y) j := by
  ext i
  rw [column_sub,← columns h hm,← columns g hn]
  have hs (a b : Vec) (P Q : Operator) :
      M.form x (P-Q) a b = M.form x P a b - M.form x Q a b := by
    simp [Lorentz.form]
  simp only [slots,difference,hs,pulled h,on_frame h]

theorem physical (hm : M.IsVacuum) (hn : N.IsVacuum) (u v : ℝ) :
    nullSum E x (Spin.conformal u v 0) (W M E x - W N F y) =
      (4:ℝ) • total (difference M N E F x y) (radial E x (u^2) (v^2)) :=
  as_maxwell h (difference_skew h g) (difference_columns h g hm hn) u v

end Vacuum.Cap.Observer
