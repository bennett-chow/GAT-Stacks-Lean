import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.MorseCoordinates
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Regular

/-! The original clipped radius cuts are regular for the canonical sublevel boundary atlas. -/
noncomputable section
open Set Manifold Metric
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Geometry Metric.SplitCone
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem contMDiff_bodyMorse_scalar {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (h : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (bodyMorseCoordinates n) 𝓘(ℝ, ℝ) ∞ f :=
  h.comp (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 n) M
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))).symm.contMDiff

/-- Changing the linear model preserves the native vanishing-differential criterion. -/
theorem isCriticalPointAt_bodyMorse_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    IsCriticalPointAt (bodyMorseCoordinates n) f p ↔ IsCriticalPointAt (𝓡 n) f p := by
  let e := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 n) M
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
  have hnew := contMDiff_bodyMorse_scalar hf
  constructor
  · intro h
    change mfderiv (bodyMorseCoordinates n) 𝓘(ℝ, ℝ) f p = 0 at h
    have he := mfderiv_comp p (hnew.mdifferentiableAt (by simp) (x := e p))
      (e.contMDiff.mdifferentiableAt (by simp) (x := p))
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = (mfderiv (bodyMorseCoordinates n) 𝓘(ℝ, ℝ) f p).comp _ at he
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0
    rw [he, h]
    ext v
    rfl
  · intro h
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0 at h
    have he := mfderiv_comp p (hf.mdifferentiableAt (by simp) (x := e.symm p))
      (e.symm.contMDiff.mdifferentiableAt (by simp) (x := p))
    change mfderiv (bodyMorseCoordinates n) 𝓘(ℝ, ℝ) f p = (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p).comp _ at he
    change mfderiv (bodyMorseCoordinates n) 𝓘(ℝ, ℝ) f p = 0
    rw [he, h]
    ext v
    rfl

/-- Every original marked radial level on the middle interval has the noncriticality
required by the canonical compact sublevel manifold-with-boundary construction. -/
theorem IsBoundaryRadius.regular_bodyMorse_level {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓡 4) ∞ M] {Q : RoundSphereQuotient (Euc 4) 3}
    {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {e u} (H : IsBoundaryRadius Q g p e u)
    (he : roundShell Q (1 / 2) 2 ⊆ e.source) {t : ℝ} (ht : t ∈ Ioo (11 / 8 : ℝ) (13 / 8)) :
    ∀ x, u x = t → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) u x := by
  intro x hx hc
  obtain ⟨w,hw⟩ := H.exists_unit_derivative he x (by simpa only [hx] using ht)
  have h := (isCriticalPointAt_bodyMorse_iff H.smooth x).mp hc
  change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x = 0 at h
  rw [h] at hw
  change (0 : ℝ) = 1 at hw
  exact zero_ne_one hw

end DifferentialGeometry.FourManifold
