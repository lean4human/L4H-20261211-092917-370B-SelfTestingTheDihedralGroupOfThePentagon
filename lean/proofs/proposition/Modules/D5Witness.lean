import D5Game
import D5Relations

open scoped Matrix BigOperators

noncomputable def d5x : ℝ := d5t / 2
noncomputable def d5y : ℝ := Real.sqrt (1-d5x^2)

theorem d5y_pos : 0 < d5y := by
  unfold d5y d5x
  apply Real.sqrt_pos.2
  nlinarith [d5t_pos,d5t_lt_one]

theorem d5xy : d5x^2+d5y^2=1 := by
  have hx : 0 ≤ 1-d5x^2 := by unfold d5x; nlinarith [d5t_pos,d5t_lt_one]
  unfold d5y
  rw [Real.sq_sqrt hx]
  ring

noncomputable def d5A0 : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
noncomputable def d5A1 : Matrix (Fin 2) (Fin 2) ℂ := !![↑d5x,↑d5y;↑d5y,-↑d5x]
noncomputable def d5B0 : Matrix (Fin 2) (Fin 2) ℂ := (d5t:ℂ) • (d5A0+d5A1)
noncomputable def d5B1 : Matrix (Fin 2) (Fin 2) ℂ := d5A0-(d5t:ℂ) • d5A1

theorem d5A0_adj : d5A0.conjTranspose=d5A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d5A0,Matrix.conjTranspose_apply]

theorem d5A1_adj : d5A1.conjTranspose=d5A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d5A1,Matrix.conjTranspose_apply]

theorem d5A0_sq : d5A0*d5A0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d5A0,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem d5A1_sq : d5A1*d5A1=1 := by
  have hxy : (d5x:ℂ)^2+(d5y:ℂ)^2=1 := by exact_mod_cast d5xy
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d5A1,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  all_goals ring_nf at hxy ⊢
  all_goals assumption

theorem d5A_anti : d5A0*d5A1+d5A1*d5A0=(d5t:ℂ) • 1 := by
  have hx : (d5t:ℂ)=2*(d5x:ℂ) := by unfold d5x; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d5A0,d5A1,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    linear_combination -hx

theorem d5B0_adj : d5B0.conjTranspose=d5B0 := by
  simp [d5B0,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,d5A0_adj,d5A1_adj]

theorem d5B1_adj : d5B1.conjTranspose=d5B1 := by
  simp [d5B1,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,d5A0_adj,d5A1_adj]

theorem d5B0_sq : d5B0*d5B0=1 := by
  have ht : (d5t:ℂ)^2+(d5t:ℂ)=1 := by exact_mod_cast d5t_eq
  have hsum : (d5A0+d5A1)*(d5A0+d5A1)=(2+(d5t:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [add_mul,mul_add,mul_add,d5A0_sq,d5A1_sq,add_smul]
    calc
      _ = (1+1)+(d5A0*d5A1+d5A1*d5A0) := by abel
      _ = _ := by rw [d5A_anti,two_smul]
  unfold d5B0
  rw [smul_mul_assoc,mul_smul_comm,hsum,smul_smul,smul_smul]
  have hc : (d5t:ℂ)*(d5t:ℂ)*(2+(d5t:ℂ))=1 := by
    linear_combination ((d5t:ℂ)+1)*ht
  rw [hc,one_smul]

theorem d5B1_sq : d5B1*d5B1=1 := by
  have ht : (d5t:ℂ)^2+(d5t:ℂ)=1 := by exact_mod_cast d5t_eq
  have hc : (d5t:ℂ)*(d5t:ℂ)=(d5t:ℂ)^2 := by ring
  unfold d5B1
  rw [sub_mul,mul_sub,mul_sub,d5A0_sq,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,d5A1_sq,smul_smul,hc]
  calc
    _ = 1-(d5t:ℂ) • (d5A0*d5A1+d5A1*d5A0)+((d5t:ℂ)^2) • 1 := by rw [smul_add]; abel
    _ = 1 := by rw [d5A_anti,smul_smul,←hc,sub_add_cancel]

noncomputable def d5project (A : Matrix (Fin 2) (Fin 2) ℂ) : d5measurement 2 :=
  fun a => if a=0 then (2:ℂ)⁻¹ • (1+A) else (2:ℂ)⁻¹ • (1-A)

theorem d5project_valid (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.conjTranspose=A)
    (hAA : A*A=1) : d5proj (d5project A) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    fin_cases a <;> simp [d5project,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,hA]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [d5project,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,hAA] <;>
      module
  · rw [Fin.sum_univ_two]
    norm_num [d5project]
    module

theorem d5project_obs (A : Matrix (Fin 2) (Fin 2) ℂ) : d5obs (d5project A)=A := by
  norm_num [d5obs,d5project]
  module

noncomputable def d5P : Fin 2 → d5measurement 2 := fun x => d5project (d5select d5A0 d5A1 x)
noncomputable def d5Q : Fin 2 → d5measurement 2 := fun x => d5project (d5select d5B0 d5B1 x)
noncomputable def d5scalar : ℝ := (Real.sqrt 2)⁻¹
noncomputable def d5psi : Fin 2 × Fin 2 → ℂ := fun ij => if ij.1=ij.2 then (d5scalar:ℂ) else 0

theorem d5scalar_pos : 0 < d5scalar := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem d5psi_norm : d5N d5psi=1 := by
  unfold d5N d5psi
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two,Complex.normSq_ofReal,d5scalar]

theorem d5witness_valid : d5valid d5psi d5P d5Q := by
  refine ⟨d5psi_norm,?_,?_⟩
  · intro x
    fin_cases x
    · exact d5project_valid _ d5A0_adj d5A0_sq
    · exact d5project_valid _ d5A1_adj d5A1_sq
  · intro x
    fin_cases x
    · exact d5project_valid _ d5B0_adj d5B0_sq
    · exact d5project_valid _ d5B1_adj d5B1_sq

theorem d5psi_left (A : Matrix (Fin 2) (Fin 2) ℂ) (ij : Fin 2 × Fin 2) :
    (d5Left A).mulVec d5psi ij=A ij.1 ij.2*(d5scalar:ℂ) := by
  rw [← d5actA_eq]
  rcases ij with ⟨i,j⟩
  simp [d5actA,d5psi]

theorem d5psi_right (A : Matrix (Fin 2) (Fin 2) ℂ) (ij : Fin 2 × Fin 2) :
    (d5Right A).mulVec d5psi ij=A ij.2 ij.1*(d5scalar:ℂ) := by
  rw [← d5actB_eq]
  rcases ij with ⟨i,j⟩
  simp [d5actB,d5psi]

theorem d5psi_left_injective : Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℂ => (d5Left A).mulVec d5psi) := by
  intro A B h
  ext i j
  have hij := congrFun h (i,j)
  change (d5Left A).mulVec d5psi (i,j)=(d5Left B).mulVec d5psi (i,j) at hij
  rw [d5psi_left,d5psi_left] at hij
  exact mul_right_cancel₀ (by exact_mod_cast d5scalar_pos.ne') hij

theorem d5psi_right_injective : Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℂ => (d5Right A).mulVec d5psi) := by
  intro A B h
  ext i j
  have hij := congrFun h (j,i)
  change (d5Right A).mulVec d5psi (j,i)=(d5Right B).mulVec d5psi (j,i) at hij
  rw [d5psi_right,d5psi_right] at hij
  exact mul_right_cancel₀ (by exact_mod_cast d5scalar_pos.ne') hij

theorem d5witness_residuals :
    (d5Left d5A0).mulVec d5psi+(d5Left d5A1).mulVec d5psi=(d5g:ℂ) • (d5Right d5B0).mulVec d5psi ∧
    (d5Left d5A0).mulVec d5psi-(d5t:ℂ) • (d5Left d5A1).mulVec d5psi=(d5Right d5B1).mulVec d5psi := by
  have ht : (d5g:ℂ)*(d5t:ℂ)=1 := by exact_mod_cast (mul_comm d5g d5t ▸ d5tg)
  constructor
  · funext ⟨i,j⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d5psi_left,d5psi_right,d5B0,Matrix.smul_apply,Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [d5A0,d5A1] <;>
      first | linear_combination -((1+(d5x:ℂ))*(d5scalar:ℂ))*ht | linear_combination -((d5y:ℂ)*(d5scalar:ℂ))*ht | linear_combination ((1+(d5x:ℂ))*(d5scalar:ℂ))*ht
  · funext ⟨i,j⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d5psi_left,d5psi_right,d5B1,Matrix.smul_apply,Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;> norm_num [d5A0,d5A1] <;> ring
