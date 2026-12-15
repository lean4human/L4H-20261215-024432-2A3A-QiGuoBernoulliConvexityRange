import Mathlib

private noncomputable def qiGuoBernoulliKernel (t : ℝ) : ℝ :=
  t / (Real.exp t - 1)

def wishpool_target_prop : Prop :=
  ∀ α : ℝ,
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ => Real.rpow t α * qiGuoBernoulliKernel (1 / t)) ↔
      1 ≤ α
