import D5Algebra
import D5Vector

open scoped Matrix BigOperators

noncomputable def d5C {ι : Type} [Fintype ι] (a b c d : ι → ℂ) : ℝ :=
  d5dot a c+d5dot a d+d5dot b c-d5t*d5dot b d

theorem d5sos {ι : Type} [Fintype ι] (a b c d : ι → ℂ)
    (ha : d5N a=1) (hb : d5N b=1) (hc : d5N c=1) (hd : d5N d=1) :
    d5t*d5N (a+b-(d5g:ℂ) • c)+d5N (a-(d5t:ℂ) • b-d) =
      2*(d5g+1-d5C a b c d) := by
  have h1 : d5N (a+b-(d5g:ℂ) • c) =
      2+d5g^2+2*d5dot a b-2*d5g*(d5dot a c+d5dot b c) := by
    rw [d5N_dot]
    simp only [d5dot_add_left,d5dot_add_right,d5dot_sub_left,d5dot_sub_right,
      d5dot_smul_left,d5dot_smul_right]
    rw [← d5N_dot a,← d5N_dot b,← d5N_dot c,ha,hb,hc]
    rw [d5dot_symm b a,d5dot_symm c a,d5dot_symm c b]
    ring
  have h2 : d5N (a-(d5t:ℂ) • b-d) =
      2+d5t^2-2*d5t*d5dot a b-2*d5dot a d+2*d5t*d5dot b d := by
    rw [d5N_dot]
    simp only [d5dot_sub_left,d5dot_sub_right,d5dot_smul_left,
      d5dot_smul_right]
    rw [← d5N_dot a,← d5N_dot b,← d5N_dot d,ha,hb,hd]
    rw [d5dot_symm b a,d5dot_symm d a,d5dot_symm d b]
    ring
  have htg2 : d5t*d5g^2=d5g := by
    calc
      d5t*d5g^2=(d5t*d5g)*d5g := by ring
      _=d5g := by rw [d5tg,one_mul]
  have hconstant : d5t*(2+d5g^2)+2+d5t^2=2*(d5g+1) := by
    calc
      d5t*(2+d5g^2)+2+d5t^2=2*d5t+d5t*d5g^2+2+d5t^2 := by ring
      _=2*(d5g+1) := by rw [htg2]; nlinarith [d5t_eq,show d5g=1+d5t from rfl]
  rw [h1,h2]
  calc
    _ = (d5t*(2+d5g^2)+2+d5t^2)-2*(d5t*d5g)*(d5dot a c+d5dot b c)
          -2*d5dot a d+2*d5t*d5dot b d := by ring
    _ = _ := by rw [hconstant,d5tg]; unfold d5C; ring

theorem d5C_le {ι : Type} [Fintype ι] (a b c d : ι → ℂ)
    (ha : d5N a=1) (hb : d5N b=1) (hc : d5N c=1) (hd : d5N d=1) :
    d5C a b c d≤d5g+1 := by
  have h := d5sos a b c d ha hb hc hd
  have hn1 := mul_nonneg d5t_pos.le (d5N_nonneg (a+b-(d5g:ℂ) • c))
  have hn2 := d5N_nonneg (a-(d5t:ℂ) • b-d)
  linarith

theorem d5relations {ι : Type} [Fintype ι] (a b c d : ι → ℂ)
    (ha : d5N a=1) (hb : d5N b=1) (hc : d5N c=1) (hd : d5N d=1)
    (he : d5C a b c d=d5g+1) :
    a+b=(d5g:ℂ) • c ∧ a-(d5t:ℂ) • b=d ∧
    c+d=(d5g:ℂ) • a ∧ c-(d5t:ℂ) • d=b := by
  have h := d5sos a b c d ha hb hc hd
  rw [he] at h
  have hn1 := d5N_nonneg (a+b-(d5g:ℂ) • c)
  have hn2 := d5N_nonneg (a-(d5t:ℂ) • b-d)
  have hz1 : d5N (a+b-(d5g:ℂ) • c)=0 := by
    by_contra hne
    have hp := mul_pos d5t_pos (lt_of_le_of_ne hn1 (Ne.symm hne))
    linarith
  have hz2 : d5N (a-(d5t:ℂ) • b-d)=0 := by rw [hz1] at h; linarith
  have h1 := sub_eq_zero.mp (d5N_eq_zero _ hz1)
  have h2 := sub_eq_zero.mp (d5N_eq_zero _ hz2)
  have htg : (d5t:ℂ)*(d5g:ℂ)=1 := by exact_mod_cast d5tg
  have ht2 : (d5t:ℂ)^2+(d5t:ℂ)=1 := by exact_mod_cast d5t_eq
  have hg : (d5g:ℂ)=1+(d5t:ℂ) := by exact_mod_cast (show d5g=1+d5t from rfl)
  have hcv : c=(d5t:ℂ) • (a+b) := by
    calc
      c = (1:ℂ) • c := by rw [one_smul]
      _ = ((d5t:ℂ)*(d5g:ℂ)) • c := by rw [htg]
      _ = (d5t:ℂ) • ((d5g:ℂ) • c) := by rw [mul_smul]
      _ = (d5t:ℂ) • (a+b) := by rw [←h1]
  refine ⟨h1,h2,?_,?_⟩
  · rw [hcv,←h2]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,hg]
    ring
  · rw [hcv,←h2]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    linear_combination (b i)*ht2

theorem d5attains_from_residuals {ι : Type} [Fintype ι] (a b c d : ι → ℂ)
    (ha : d5N a=1) (hb : d5N b=1) (hc : d5N c=1) (hd : d5N d=1)
    (h1 : a+b=(d5g:ℂ) • c) (h2 : a-(d5t:ℂ) • b=d) :
    d5C a b c d=d5g+1 := by
  have h := d5sos a b c d ha hb hc hd
  rw [h1,h2,sub_self,sub_self] at h
  have hn : d5N (0 : ι → ℂ)=0 := by simp [d5N]
  rw [hn] at h
  linarith
