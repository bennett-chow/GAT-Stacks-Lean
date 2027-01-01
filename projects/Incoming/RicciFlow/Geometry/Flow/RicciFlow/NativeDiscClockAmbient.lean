/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockVolume

/-! # One compact comparison for the affine backgrounds -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [CompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- The constant is chosen upstairs before the open set,
the physical clock and the interpolating background. -/
def nativeDiscClockAmbientContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ C₀ C₁ : Form E M 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
    ∃ H : ℝ, 0 < H ∧ ∀ Ω : TopologicalSpace.Opens M,
      let R := fun C : Form E M 2 =>
        DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val C
      let G := h.restrictOpen Ω
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
      CanonicalKahlerPotential.IsKahler G ∧ IsFiniteMeasure (riemannianVolumeMeasure II Ω G) ∧
      ∀ (χ : Form E Ω 2) (T : ℝ), 0 < T → R C₀ + T • χ = R C₁ →
        ∀ t ∈ Icc 0 T, IsSemipositive11 (H • canonicalFundamentalForm G - (R C₀ + t • χ))

open private finite_open_volume kahler_open from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private open_reference_pull from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private lemma ambient_mix (A B : Form E M 2) (ha : IsSemipositive11 A)
    (hb : IsSemipositive11 B) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsSemipositive11 (c • A + d • B) := by
  constructor
  · intro x v w
    exact congrArg₂ (· + ·) (congrArg (c * ·) (ha.1 x v w)) (congrArg (d * ·) (hb.1 x v w))
  intro x v
  exact add_nonneg (mul_nonneg hc (ha.2 x v)) (mul_nonneg hd (hb.2 x v))

private lemma ambient_upper (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahler.Hermitian h) (A : Form E M 2) (ha : IsClosedReal11 A) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, c ≤ H → ∀ Ω : TopologicalSpace.Opens M,
      IsSemipositive11 (H • canonicalFundamentalForm (h.restrictOpen Ω) -
        DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val A) := by
  obtain ⟨c, hc, _, hb⟩ := CompactMixedSquareBound.exists_compact_real11_domination
    h hh A ha.2 isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  refine ⟨c, hc, ?_⟩
  intro H hH Ω
  let B := canonicalFundamentalForm h
  have hu : IsSemipositive11 (H • B - A) := by
    rw [show H • B - A = (H - c) • B + (1 : ℝ) • (c • B - A) by module]
    exact ambient_mix _ _ (hermitian_reference h hh) hb _ _ (sub_nonneg.mpr hH) zero_le_one
  rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen]
  exact open_reference_pull (j := (Subtype.val : Ω → M)) contMDiff_subtype_val B A H hu

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
private lemma ambient_segment (A B χ : Form E M 2) (T t : ℝ) (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (ha : IsSemipositive11 (B - A))
    (hz : IsSemipositive11 (B - (A + T • χ))) :
    IsSemipositive11 (B - (A + t • χ)) := by
  have hr : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
  have he : B - (A + t • χ) =
      (1 - t / T) • (B - A) + (t / T) • (B - (A + T • χ)) := by
    rw [smul_sub (t / T), smul_add (t / T), smul_smul, div_mul_cancel₀ _ hT.ne']
    module
  rw [he]
  exact ambient_mix _ _ ha hz _ _ hr (div_nonneg ht.1 hT.le)

/-- Dominate each endpoint on the compact manifold before
restricting and interpolating, even if the endpoints degenerate. -/
theorem native_disc_clock_ambient (h : SmoothRiemannianMetric II M) :
    nativeDiscClockAmbientContract h := by
  intro hh C₀ C₁ h₀ h₁
  obtain ⟨c, hc, hA⟩ := ambient_upper h hh.1 C₀ h₀
  obtain ⟨d, _, hZ⟩ := ambient_upper h hh.1 C₁ h₁
  refine ⟨max c d, hc.trans_le (le_max_left _ _), ?_⟩
  intro Ω R G
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  refine ⟨kahler_open h hh Ω, finite_open_volume h Ω, ?_⟩
  intro χ T hT he t ht
  apply ambient_segment (R C₀) _ χ T t hT ht (hA _ (le_max_left _ _) Ω)
  rw [he]
  exact hZ _ (le_max_right _ _) Ω

end DifferentialGeometry.PDE.RicciFlow
end
