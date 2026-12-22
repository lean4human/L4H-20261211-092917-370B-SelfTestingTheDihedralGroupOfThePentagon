import Mathlib

open scoped Matrix BigOperators

noncomputable def d5t : ℝ := (Real.sqrt 5 - 1) / 2
noncomputable def d5g : ℝ := 1 + d5t

theorem d5t_pos : 0 < d5t := by
  unfold d5t
  have h := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have h0 := Real.sqrt_nonneg 5
  nlinarith
theorem d5t_lt_one : d5t < 1 := by
  unfold d5t
  have h := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have h0 := Real.sqrt_nonneg 5
  nlinarith
theorem d5g_pos : 0 < d5g := by unfold d5g; linarith [d5t_pos]
theorem d5t_eq : d5t ^ 2 + d5t = 1 := by
  unfold d5t
  nlinarith [Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)]
theorem d5tg : d5t * d5g = 1 := by unfold d5g; nlinarith [d5t_eq]
theorem d5g_sq : d5g ^ 2 = 2 + d5t := by unfold d5g; nlinarith [d5t_eq]
theorem d5g_inv : d5g⁻¹ = d5t := by
  field_simp [d5g_pos.ne']
  nlinarith [d5tg]

def d5mark (i : Fin 2) : DihedralGroup 5 := DihedralGroup.sr (if i=0 then 0 else 1)

def d5marked (word : List (Fin 2 × Bool)) : DihedralGroup 5 :=
  word.foldr (fun l g => (if l.2 then (d5mark l.1)⁻¹ else d5mark l.1)*g) 1

theorem d5mark_inv (i : Fin 2) : (d5mark i)⁻¹ = d5mark i := by
  simp [d5mark]

theorem d5mark_zero : d5mark 0 = DihedralGroup.sr 0 := rfl
theorem d5mark_one : d5mark 1 = DihedralGroup.sr 1 := rfl

theorem d5mark_generates (g : DihedralGroup 5) : ∃ w, d5marked w = g := by
  cases g with
  | r j =>
    fin_cases j
    all_goals
      first
      | exact ⟨[], by decide⟩
      | exact ⟨[(0,false),(1,false)], by decide⟩
      | exact ⟨[(0,false),(1,false),(0,false),(1,false)], by decide⟩
      | exact ⟨[(0,false),(1,false),(0,false),(1,false),(0,false),(1,false)], by decide⟩
      | exact ⟨[(0,false),(1,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,false)], by decide⟩
  | sr j =>
    fin_cases j
    all_goals
      first
      | exact ⟨[(0,false)], by decide⟩
      | exact ⟨[(1,false)], by decide⟩
      | exact ⟨[(0,false),(0,false),(1,false),(0,false),(1,false)], by decide⟩
      | exact ⟨[(0,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,false)], by decide⟩
      | exact ⟨[(0,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,false),(0,false),(1,false)], by decide⟩

def d5select {ι : Type} (A B : Matrix ι ι ℂ) (i : Fin 2) : Matrix ι ι ℂ :=
  if i=0 then A else B

def d5orbit {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) : DihedralGroup 5 → ι → ℂ
  | .r j => ((A*B)^j.val).mulVec ψ
  | .sr j => A.mulVec (((A*B)^j.val).mulVec ψ)

def d5word {ι : Type} [Fintype ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) (word : List (Fin 2 × Bool)) : ι → ℂ :=
  word.foldr (fun l v => (d5select A B l.1).mulVec v) ψ

theorem d5orbit_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) : d5orbit A B ψ 1 = ψ := by
  change ((A*B)^0).mulVec ψ = ψ
  simp

theorem d5orbit_step {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hA : A*A=1) (hB : B*B=1) (h5 : ((A*B)^5).mulVec ψ=ψ)
    (i : Fin 2) (g : DihedralGroup 5) :
    (d5select A B i).mulVec (d5orbit A B ψ g) = d5orbit A B ψ (d5mark i*g) := by
  have hAR : A*(A*B)=B := by rw [← mul_assoc,hA,one_mul]
  have hBA_R : (B*A)*(A*B)=1 := by rw [mul_assoc,← mul_assoc A A B,hA,one_mul,hB]
  have hwrap : (B*A).mulVec ψ = ((A*B)^4).mulVec ψ := by
    calc
      (B*A).mulVec ψ = (B*A).mulVec (((A*B)^5).mulVec ψ) := by rw [h5]
      _ = ((B*A)*((A*B)^5)).mulVec ψ := by rw [Matrix.mulVec_mulVec]
      _ = ((A*B)^4).mulVec ψ := by
        rw [pow_succ',←mul_assoc,hBA_R,one_mul]
  have hstepR (k : ℕ) : B.mulVec (((A*B)^k).mulVec ψ) =
      A.mulVec (((A*B)^(k+1)).mulVec ψ) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,pow_succ',←mul_assoc,hAR]
  have hstepS (k : ℕ) : B.mulVec (A.mulVec (((A*B)^(k+1)).mulVec ψ)) =
      ((A*B)^k).mulVec ψ := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,pow_succ',←mul_assoc (B*A) (A*B),hBA_R,one_mul]
  have hadd (j : ZMod 5) : (1+j).val = if j.val=4 then 0 else j.val+1 := by
    fin_cases j <;> decide
  have hsub (j : ZMod 5) : (j-1).val = if j.val=0 then 4 else j.val-1 := by
    fin_cases j <;> decide
  fin_cases i
  · cases g with
    | r j =>
      change A.mulVec (((A*B)^j.val).mulVec ψ) = d5orbit A B ψ (DihedralGroup.sr 0 * DihedralGroup.r j)
      rw [DihedralGroup.sr_mul_r,zero_add]
      rfl
    | sr j =>
      change A.mulVec (A.mulVec (((A*B)^j.val).mulVec ψ)) = d5orbit A B ψ (DihedralGroup.sr 0 * DihedralGroup.sr j)
      rw [DihedralGroup.sr_mul_sr,sub_zero,Matrix.mulVec_mulVec,hA,Matrix.one_mulVec]
      rfl
  · cases g with
    | r j =>
      change B.mulVec (((A*B)^j.val).mulVec ψ) = d5orbit A B ψ (DihedralGroup.sr 1 * DihedralGroup.r j)
      rw [DihedralGroup.sr_mul_r]
      change B.mulVec (((A*B)^j.val).mulVec ψ) = A.mulVec (((A*B)^(1+j).val).mulVec ψ)
      rw [hadd]
      split
      · rename_i h
        rw [h,pow_zero,Matrix.one_mulVec]
        exact (hstepR 4).trans (congrArg A.mulVec h5)
      · exact hstepR j.val
    | sr j =>
      change B.mulVec (A.mulVec (((A*B)^j.val).mulVec ψ)) = d5orbit A B ψ (DihedralGroup.sr 1 * DihedralGroup.sr j)
      rw [DihedralGroup.sr_mul_sr]
      change B.mulVec (A.mulVec (((A*B)^j.val).mulVec ψ)) = ((A*B)^(j-1).val).mulVec ψ
      rw [hsub]
      split
      · rename_i h
        rw [h,pow_zero,Matrix.one_mulVec,Matrix.mulVec_mulVec]
        exact hwrap
      · rename_i h
        have hj : j.val-1+1=j.val := by omega
        exact hj ▸ hstepS (j.val-1)

theorem d5word_orbit {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hA : A*A=1) (hB : B*B=1) (h5 : ((A*B)^5).mulVec ψ=ψ)
    (w : List (Fin 2 × Bool)) :
    d5word A B ψ w = d5orbit A B ψ (d5marked w) := by
  induction w with
  | nil => simp [d5word,d5marked,d5orbit_one]
  | cons l rest ih =>
    change (d5select A B l.1).mulVec (d5word A B ψ rest) =
      d5orbit A B ψ ((if l.2 then (d5mark l.1)⁻¹ else d5mark l.1) * d5marked rest)
    rw [ih,d5mark_inv,ite_self]
    exact d5orbit_step A B ψ hA hB h5 l.1 _

theorem d5word_rel {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) (hA : A*A=1) (hB : B*B=1)
    (h5 : ((A*B)^5).mulVec ψ=ψ) (w : List (Fin 2 × Bool))
    (hw : d5marked w=1) : d5word A B ψ w=ψ := by
  rw [d5word_orbit A B ψ hA hB h5,hw,d5orbit_one]
