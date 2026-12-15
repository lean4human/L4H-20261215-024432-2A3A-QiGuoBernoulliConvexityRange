import Target

open Filter Set
open scoped Topology

private noncomputable def QG.kernel (s : ℝ) : ℝ :=
  s / (Real.exp s - 1)

private noncomputable def QG.kernelDeriv (s : ℝ) : ℝ :=
  (Real.exp s - 1 - s * Real.exp s) / (Real.exp s - 1)^2

private theorem QG.den_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)

private theorem QG.kernel_pos {s : ℝ} (hs : 0 < s) : 0 < QG.kernel s :=
  div_pos hs (QG.den_pos hs)

private theorem QG.kernel_le_one {s : ℝ} (hs : 0 < s) : QG.kernel s ≤ 1 := by
  apply (div_le_iff₀ (QG.den_pos hs)).mpr
  linarith [Real.add_one_le_exp s]

private theorem QG.hasDeriv_kernel {s : ℝ} (hs : 0 < s) :
    HasDerivAt QG.kernel (QG.kernelDeriv s) s := by
  unfold QG.kernel QG.kernelDeriv
  simpa only [id_eq, one_mul] using
    (hasDerivAt_id s).fun_div ((Real.hasDerivAt_exp s).sub_const 1) (QG.den_pos hs).ne'

private theorem QG.kernelDeriv_nonpos (s : ℝ) : QG.kernelDeriv s ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

private theorem QG.curvature_num_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (s - 2) * Real.exp s + s + 2 := by
  have hg (x : ℝ) :
      HasDerivAt (fun t : ℝ => (t - 1) * Real.exp t + 1) (x * Real.exp x) x := by
    convert (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1
      using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hm : MonotoneOn (fun t : ℝ => (t - 1) * Real.exp t + 1) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    · exact fun x _ => (hg x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg x).hasDerivWithinAt
    · intro x hx
      exact mul_nonneg (interior_subset hx) (Real.exp_pos x).le
  have hh (x : ℝ) :
      HasDerivAt (fun t : ℝ => (t - 2) * Real.exp t + t + 2)
        ((x - 1) * Real.exp x + 1) x := by
    convert ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2 using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hm' : MonotoneOn (fun t : ℝ => (t - 2) * Real.exp t + t + 2) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    · exact fun x _ => (hh x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh x).hasDerivWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      simpa [Real.exp_zero] using hm (by simp) hx' hx'
  simpa [Real.exp_zero] using hm' (by simp) hs hs

private noncomputable def QG.kernelSecond (s : ℝ) : ℝ :=
  Real.exp s * ((s - 2) * Real.exp s + s + 2) / (Real.exp s - 1)^3

private theorem QG.kernelSecond_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ QG.kernelSecond s :=
  div_nonneg (mul_nonneg (Real.exp_pos s).le (QG.curvature_num_nonneg hs.le))
    (pow_nonneg (QG.den_pos hs).le _)

private theorem QG.hasDeriv_kernelDeriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt QG.kernelDeriv (QG.kernelSecond s) s := by
  have he := Real.hasDerivAt_exp s
  have hd := he.sub_const 1
  have hp := (hasDerivAt_id s).mul he
  have hn := hd.sub hp
  have hdpos := (QG.den_pos hs).ne'
  convert hn.div (hd.pow 2) (pow_ne_zero 2 hdpos) using 1
  all_goals first | rfl | (simp only [QG.kernelSecond, id_eq, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]; field_simp; ring)

private noncomputable def QG.family (a t : ℝ) : ℝ :=
  t ^ a * QG.kernel (1 / t)

private noncomputable def QG.familyDeriv (a t : ℝ) : ℝ :=
  a * t ^ (a - 1) * QG.kernel (1 / t) -
    t ^ (a - 2) * QG.kernelDeriv (1 / t)

private theorem QG.hasDeriv_recip {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t^2)) t := by
  simpa [one_div, neg_div] using (hasDerivAt_inv ht.ne')

private theorem QG.hasDeriv_family (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (QG.family a) (QG.familyDeriv a t) t := by
  have hi := QG.hasDeriv_recip ht
  have hk := QG.hasDeriv_kernel (one_div_pos.mpr ht)
  have hp := Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne')
  convert hp.mul (hk.comp t hi) using 1
  all_goals try rfl
  simp only [QG.familyDeriv, Function.comp_apply]
  rw [Real.rpow_sub ht a 2, Real.rpow_two]
  ring

private noncomputable def QG.familySecond (a t : ℝ) : ℝ :=
  a * (a - 1) * t ^ (a - 2) * QG.kernel (1 / t) -
    (2 * (a - 1)) * t ^ (a - 3) * QG.kernelDeriv (1 / t) +
    t ^ (a - 4) * QG.kernelSecond (1 / t)

private theorem QG.hasDeriv_familyDeriv (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (QG.familyDeriv a) (QG.familySecond a t) t := by
  have hi := QG.hasDeriv_recip ht
  have hk := (QG.hasDeriv_kernel (one_div_pos.mpr ht)).comp t hi
  have hk' := (QG.hasDeriv_kernelDeriv (one_div_pos.mpr ht)).comp t hi
  have h₁ := Real.hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl ht.ne')
  have h₂ := Real.hasDerivAt_rpow_const (x := t) (p := a - 2) (Or.inl ht.ne')
  convert ((h₁.const_mul a).mul hk).sub (h₂.mul hk') using 1
  all_goals try rfl
  simp only [QG.familySecond, Function.comp_apply]
  have e₁ : a - 1 - 1 = a - 2 := by ring
  have e₂ : a - 2 - 1 = a - 3 := by ring
  have e₃ : a - 3 = (a - 1) - 2 := by ring
  have e₄ : a - 4 = (a - 2) - 2 := by ring
  rw [e₁, e₂, e₃, e₄, Real.rpow_sub ht (a - 1) 2, Real.rpow_sub ht (a - 2) 2,
    Real.rpow_two]
  ring

private theorem QG.convex_family {a : ℝ} (ha : 1 ≤ a) :
    ConvexOn ℝ (Ioi 0) (QG.family a) := by
  have h₁ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) := QG.hasDeriv_family a hx
  have h₂ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (deriv (QG.family a)) (QG.familySecond a x) x := by
    apply (QG.hasDeriv_familyDeriv a hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (h₁ y hy).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Ioi _)
    (fun x hx => (h₁ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₂ x hx).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (deriv (QG.family a)) x
  rw [(h₂ x hx).deriv, QG.familySecond]
  have hx' : 0 < x := hx
  have hs := one_div_pos.mpr hx'
  have hp : 0 ≤ 2 * (a - 1) * x ^ (a - 3) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha)) (Real.rpow_nonneg hx'.le _)
  refine add_nonneg (sub_nonneg.mpr ?_) ?_
  · exact (mul_nonpos_of_nonneg_of_nonpos hp (QG.kernelDeriv_nonpos (1 / x))).trans
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha))
        (Real.rpow_nonneg hx'.le _)) (QG.kernel_pos hs).le)
  · exact mul_nonneg (Real.rpow_nonneg hx'.le _) (QG.kernelSecond_nonneg hs)

private theorem QG.family_pos (a : ℝ) {t : ℝ} (ht : 0 < t) : 0 < QG.family a t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (QG.kernel_pos (one_div_pos.mpr ht))

private theorem QG.tendsto_family_recip (a : ℝ) :
    Tendsto (fun s : ℝ => QG.family a (1 / s)) atTop (𝓝 0) := by
  have hn : Tendsto (fun s : ℝ => s ^ (1 - a) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - a) 1 zero_lt_one
  have he : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hd : Tendsto (fun s : ℝ => 1 - Real.exp (-s)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have h := hn.div hd one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Pi.div_apply]
  rw [QG.family, one_div, Real.inv_rpow hs.le, QG.kernel, one_div,
    inv_inv, Real.rpow_sub hs, Real.rpow_one, Real.exp_neg]
  have hp := (Real.rpow_pos_of_pos hs a).ne'
  have he' := (Real.exp_pos s).ne'
  have hd' := (QG.den_pos hs).ne'
  field_simp

private theorem QG.exponent_ge_one {a : ℝ}
    (hc : ConvexOn ℝ (Ioi 0) (QG.family a)) : 1 ≤ a := by
  by_contra! ha
  have h₁ : 0 < QG.family a 1 := QG.family_pos a zero_lt_one
  have nearZero := (QG.tendsto_family_recip a).eventually_lt_const h₁
  obtain ⟨s, hs, hsmall⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and nearZero).exists
  let x : ℝ := 1 / s
  have hs' : 0 < s := zero_lt_one.trans hs
  have hx : 0 < x := one_div_pos.mpr hs'
  have hx1 : x < 1 := (div_lt_iff₀ hs').mpr (by simpa using hs)
  let slope : ℝ := (QG.family a 1 - QG.family a x) / (1 - x)
  have hslope : 0 < slope := div_pos (sub_pos.mpr hsmall) (sub_pos.mpr hx1)
  have ht : Tendsto (fun y : ℝ => y ^ (a - 1)) atTop (𝓝 0) := by
    have hneg : 0 < 1 - a := sub_pos.mpr ha
    simpa only [neg_sub] using tendsto_rpow_neg_atTop hneg
  obtain ⟨y, hy, hySmall⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (ht.eventually_lt_const (half_pos hslope))).exists
  have hy1 : 1 < y := (by norm_num : (1 : ℝ) < 2).trans hy
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hSec := hc.slope_mono_adjacent (x := x) (y := 1) (z := y) hx hy0 hx1 hy1
  have hSec' := (le_div_iff₀ (sub_pos.mpr hy1)).mp hSec
  change slope * (y - 1) ≤ QG.family a y - QG.family a 1 at hSec'
  have hUpper : QG.family a y ≤ y * y ^ (a - 1) := by
    rw [QG.family, Real.rpow_sub_one hy0.ne', mul_div_cancel₀ _ hy0.ne']
    exact mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) (QG.kernel_le_one (one_div_pos.mpr hy0))
  have hstrict : y * y ^ (a - 1) < y * (slope / 2) :=
    mul_lt_mul_of_pos_left hySmall hy0
  have hCompare : y * (slope / 2) ≤ slope * (y - 1) := by
    nlinarith [mul_nonneg hslope.le (show 0 ≤ y - 2 by linarith)]
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ a : ℝ, ConvexOn ℝ (Ioi 0) (QG.family a) ↔ 1 ≤ a
  exact fun _ => ⟨QG.exponent_ge_one, QG.convex_family⟩
