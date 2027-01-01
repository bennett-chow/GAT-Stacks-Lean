/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricGermVariation
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricPairing
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan

/-! # The metric pullback derivative on a characteristic germ

The metric-time and transport-time derivatives are kept separate until
the genuine joint chain rule combines them. This applies to the actual
partial characteristic map on its open survival domain.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- The frozen metric pairing along a local negative-velocity map has
derivative minus its actual Lie derivative at the image point. -/
theorem characteristic_metric_pairing_hasDerivAt_of_velocity_germ
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : ℝ → M → M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) (t, x))
    (hode : ∀ᶠ y in 𝓝 x, HasMFDerivAt 𝓘(ℝ) I (fun r => Φ r y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X (Φ t y))))) :
    HasDerivAt (fun r => g.inner (Φ r x)
      (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w))
      (-lieDerivMetric g X (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w)) t := by
  have loc : ContMDiffAt 𝓘(ℝ) I ∞ (fun r => Φ r x) t :=
    hΦ.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have tangent (u : TangentSpace I x) : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun r => (⟨Φ r x,mfderiv I I (Φ r) x u⟩ : TangentBundle I M)) t := by
    have ch := hΦ.mfderiv Φ (fun _ => x) (m := ∞) contMDiffAt_const (by simp)
    exact ContMDiffAt.clm_apply_of_inCoordinates (IB₁ := I) (IB₂ := I) (IM := 𝓘(ℝ))
      (b₁ := fun _ : ℝ => x) (b₂ := fun r => Φ r x)
      (ϕ := fun r => mfderiv I I (Φ r) x) (v := fun _ => u) ch contMDiffAt_const loc
  have hd := inner_deriv_at (I := I) (n := ∞) (by simp) g (fun r => Φ r x)
    (fun r => mfderiv I I (Φ r) x v) (fun r => mfderiv I I (Φ r) x w) t loc
    (differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((tangent v).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)))
    (differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((tangent w).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)))
  have hv := characteristic_covDeriv_pushforward_of_velocity_germ g X Φ t x v hΦ hode
  have hw := characteristic_covDeriv_pushforward_of_velocity_germ g X Φ t x w hΦ hode
  apply hd.congr_deriv
  rw [hv,hw]
  simp only [map_neg,neg_apply]
  rw [cartan_formula_for_lie_deriv_metric]
  ring

/-- The accepted metric/Lie evolution and the true local characteristic
velocity give the ordinary pullback metric derivative. The physical time
may be negative, and the map need only exist as a smooth local germ. -/
theorem characteristic_pullback_metric_hasDerivAt_of_velocity_germ
    (g : ℝ → SmoothRiemannianMetric I M) {a b t A : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (ht : t ∈ Ioo a b)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : ℝ → M → M)
    (x : M) (v w : TangentSpace I x)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) (t, x))
    (hode : ∀ᶠ y in 𝓝 x, HasMFDerivAt 𝓘(ℝ) I (fun r => Φ r y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X (Φ t y)))))
    (metric : ∀ (y : M) (u z : TangentSpace I y),
      HasDerivAt (fun r => (g r).inner y u z)
        (lieDerivMetric (g t) X y u z - (g t).inner y u z / (A - t)) t) :
    let G (r : ℝ) := (g r).inner (Φ r x)
      (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w)
    HasDerivAt G (-G t/(A-t)) t := by
  intro G
  let Q (p : ℝ × ℝ) := (g p.1).inner (Φ p.2 x)
    (mfderiv I I (Φ p.2) x v) (mfderiv I I (Φ p.2) x w)
  have cf := characteristic_metric_pairing_joint_contMDiffAt g hg ht Φ x v w hΦ
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt] at cf
  have hQ : HasFDerivAt Q (fderiv ℝ Q (t,t)) (t,t) :=
    (cf.differentiableAt (by simp)).hasFDerivAt
  have first := hQ.comp_hasDerivAt (f := fun r => (r, t)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t t))
  have second := hQ.comp_hasDerivAt (f := fun r => (t, r)) t
    ((hasDerivAt_const t t).prodMk (hasDerivAt_id t))
  have one := metric (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w)
  have two := characteristic_metric_pairing_hasDerivAt_of_velocity_germ (g t) X Φ t x v w
    hΦ hode
  have firstEq := first.unique one
  have secondEq := second.unique two
  have diag := hQ.comp_hasDerivAt (f := fun r => (r, r)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  apply diag.congr_deriv
  have hsum : (fderiv ℝ Q (t,t)) (1, 1) =
      (fderiv ℝ Q (t,t)) (1, 0)+(fderiv ℝ Q (t,t)) (0, 1) := by
    rw [← map_add]
    congr 1
    ext <;> norm_num
  rw [hsum,firstEq,secondEq]
  change (_-G t/(A-t)) + -_ = -G t/(A-t)
  ring

end RicciFlow.VolumeDichotomy
