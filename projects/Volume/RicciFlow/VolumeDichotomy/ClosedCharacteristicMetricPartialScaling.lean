/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricGermPairing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Finite metric homothety from local characteristic germs

Only the actual germs along one surviving trajectory are needed. In particular,
there is no global diffeomorphism family or completeness hypothesis.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- On a closed surviving trajectory segment, the genuine local characteristic
velocity and metric evolution imply constancy of the pullback pairing divided
by age, including both endpoint times. -/
theorem characteristic_local_pullback_metric_div_age_eq
    (g : ℝ → SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {a b s t A : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a < s) (hst : s ≤ t) (htb : t < b) (htA : t < A)
    (Φ : ℝ → M → M) (x : M) (v w : TangentSpace I x)
    (flow : ∀ q ∈ Icc s t,
      ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) (q, x))
    (ode : ∀ q ∈ Ioo s t, ∀ᶠ y in 𝓝 x,
      HasMFDerivAt 𝓘(ℝ) I (fun r => Φ r y) q
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X q (Φ q y)))))
    (metric : ∀ q ∈ Ioo s t, ∀ (y : M) (u z : TangentSpace I y),
      HasDerivAt (fun r => (g r).inner y u z)
        (lieDerivMetric (g q) (X q) y u z - (g q).inner y u z / (A - q)) q) :
    let G (r : ℝ) := (g r).inner (Φ r x)
      (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w)
    G s / (A - s) = G t / (A - t) := by
  intro G
  let H (r : ℝ) := G r / (A - r)
  have cont : ContinuousOn H (Icc s t) := by
    intro q hq
    have hq' : q ∈ Ioo a b := ⟨has.trans_le hq.1, hq.2.trans_lt htb⟩
    have cf := characteristic_metric_pairing_joint_contMDiffAt g hg hq' Φ x v w (flow q hq)
    have cg : ContinuousAt G q :=
      cf.continuousAt.comp (f := fun r : ℝ => (r, r))
        (continuousAt_id.prodMk continuousAt_id)
    exact (cg.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr (hq.2.trans_lt htA)).ne').continuousWithinAt
  have deriv (q : ℝ) (hq : q ∈ Ioo s t) : HasDerivAt H 0 q := by
    have hq' : q ∈ Ioo a b := ⟨has.trans hq.1, hq.2.trans htb⟩
    have dg := characteristic_pullback_metric_hasDerivAt_of_velocity_germ g hg hq'
      (X q) Φ x v w (flow q (Ioo_subset_Icc_self hq)) (ode q hq) (metric q hq)
    have pos := sub_pos.mpr (hq.2.trans htA)
    have dh := dg.div ((hasDerivAt_id q).const_sub A) pos.ne'
    apply dh.congr_deriv
    simp only [id_eq]
    field_simp [pos.ne']
    ring
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  · obtain ⟨q, hq, h⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hst cont deriv
    have hzero : H t - H s = 0 :=
      (div_eq_zero_iff).mp h.symm |>.resolve_right (sub_pos.mpr hst).ne'
    exact (sub_eq_zero.mp hzero).symm

end RicciFlow.VolumeDichotomy
