import D5Optimal

open scoped Matrix BigOperators

theorem d5Left_pow {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) (k : ℕ) :
    @d5Left dA dB (A^k)=(d5Left A)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,d5Left_one]
  | succ k ih => rw [pow_succ,d5Left_mul,ih,pow_succ]

theorem d5Right_pow {dA dB : ℕ} (A : Matrix (Fin dB) (Fin dB) ℂ) (k : ℕ) :
    @d5Right dA dB (A^k)=(d5Right A)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,d5Right_one]
  | succ k ih => rw [pow_succ,d5Right_mul,ih,pow_succ]

theorem d5A_order : (d5A0*d5A1)^5=1 := by
  have h := (d5optimal_fifth d5psi d5P d5Q d5witness_optimal).1
  rw [d5witness_ops.1,d5witness_ops.2.1,←d5Left_mul,←d5Left_pow] at h
  apply d5psi_left_injective
  change (d5Left ((d5A0*d5A1)^5)).mulVec d5psi = (d5Left 1).mulVec d5psi
  rw [h,d5Left_one,Matrix.one_mulVec]

theorem d5B_order : (d5B0*d5B1)^5=1 := by
  have h := (d5optimal_fifth d5psi d5P d5Q d5witness_optimal).2
  rw [d5witness_ops.2.2.1,d5witness_ops.2.2.2,←d5Right_mul,←d5Right_pow] at h
  apply d5psi_right_injective
  change (d5Right ((d5B0*d5B1)^5)).mulVec d5psi = (d5Right 1).mulVec d5psi
  rw [h,d5Right_one,Matrix.one_mulVec]

theorem d5A0_ne_one : d5A0≠1 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) h
  norm_num [d5A0,Matrix.one_apply] at he

theorem d5A_ne : d5A0≠d5A1 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [d5A0,d5A1] at he
  exact d5y_pos.ne' (by exact_mod_cast he.symm)

theorem d5B0_ne_one : d5B0≠1 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [d5B0,d5A0,d5A1,Matrix.one_apply] at he
  exact he.elim d5t_pos.ne' d5y_pos.ne'

theorem d5B_ne : d5B0≠d5B1 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  have ht : (d5t:ℂ) ≠ 0 := by exact_mod_cast d5t_pos.ne'
  have hy : (d5y:ℂ) ≠ 0 := by exact_mod_cast d5y_pos.ne'
  norm_num [d5B0,d5B1,d5A0,d5A1] at he
  have hh : (d5t:ℂ)*(d5y:ℂ)=0 := by linear_combination he/2
  exact (mul_ne_zero ht hy) hh

theorem d5mul_ne_one {G : Type} [Monoid G] (A B : G) (hA : A*A=1) (hne : A≠B) : A*B≠1 := by
  intro h
  apply hne
  calc
    A = A*(A*B) := by rw [h,mul_one]
    _ = B := by rw [←mul_assoc,hA,one_mul]

theorem d5faithful_matrix {G : Type} [Monoid G] (A B : G) (hA : A*A=1)
    (hAi : A≠1) (hAB : A≠B) (h5 : (A*B)^5=1) (g : DihedralGroup 5) :
    (match g with | .r j => (A*B)^j.val | .sr j => A*(A*B)^j.val)=1 → g=1 := by
  let R := A*B
  have hn : R≠1 := d5mul_ne_one A B hA hAB
  have hr : orderOf R=5 := by
    have hd : orderOf R ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr h5
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h1 | h5'
    · exact False.elim (hn (orderOf_eq_one_iff.mp h1))
    · exact h5'
  cases g with
  | r j =>
    intro h
    change R^j.val=1 at h
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [hr] at hd
    have h0 : j.val=0 := by
      by_contra hne
      exact (not_le_of_gt (ZMod.val_lt j)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
    have hj : j=0 := ZMod.val_injective 5 (h0.trans (ZMod.val_zero (n := 5)).symm)
    rw [hj]
    rfl
  | sr j =>
    intro h
    change A*R^j.val=1 at h
    have he : A=R^j.val := by
      calc
        A = A*(A*R^j.val) := by rw [h,mul_one]
        _ = R^j.val := by rw [←mul_assoc,hA,one_mul]
    have hA5 : A^5=1 := by rw [he,←pow_mul,mul_comm,pow_mul,h5,one_pow]
    have hA2 : A^2=1 := by rw [pow_two,hA]
    have h1 : A^5=A := by
      calc
        A^5=(A^2)^2*A := by rw [←pow_mul,←pow_succ]
        _=A := by rw [hA2,one_pow,one_mul]
    exact False.elim (hAi (h1.symm.trans hA5))

theorem d5A_orbit_faithful (g : DihedralGroup 5) :
    d5orbit (d5Left d5A0) (d5Left d5A1) d5psi g=d5psi → g=1 := by
  intro h
  apply d5faithful_matrix d5A0 d5A1 d5A0_sq d5A0_ne_one d5A_ne d5A_order g
  apply d5psi_left_injective
  change (d5Left _).mulVec d5psi=(d5Left 1).mulVec d5psi
  rw [d5Left_one,Matrix.one_mulVec]
  cases g with
  | r j => rw [d5Left_pow,d5Left_mul]; exact h
  | sr j => rw [d5Left_mul,d5Left_pow,d5Left_mul,←Matrix.mulVec_mulVec]; exact h

theorem d5B_orbit_faithful (g : DihedralGroup 5) :
    d5orbit (d5Right d5B0) (d5Right d5B1) d5psi g=d5psi → g=1 := by
  intro h
  apply d5faithful_matrix d5B0 d5B1 d5B0_sq d5B0_ne_one d5B_ne d5B_order g
  apply d5psi_right_injective
  change (d5Right _).mulVec d5psi=(d5Right 1).mulVec d5psi
  rw [d5Right_one,Matrix.one_mulVec]
  cases g with
  | r j => rw [d5Right_pow,d5Right_mul]; exact h
  | sr j => rw [d5Right_mul,d5Right_pow,d5Right_mul,←Matrix.mulVec_mulVec]; exact h
