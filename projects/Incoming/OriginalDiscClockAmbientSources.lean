/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAmbient
import OriginalDiscClockVolumeSources

/-! # Uniform physical mass from an interior pole on the resolution -/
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

/-- An interior pole and the pointwise affine equation give
a uniform mass ceiling. The slice potential bounds need only
hold on proper intervals and are absent from the ceiling. -/
def nativeDiscResolutionMassContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ C₀ C₁ : Form E M 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
    ∃ H : ℝ, 0 < H ∧ ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω],
      let A := DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val C₀
      let Z := DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val C₁
      let G := h.restrictOpen Ω
      let ν := riemannianVolumeMeasure II Ω G
      ∀ k : ℕ, Module.finrank ℂ E = k + 1 →
      ∀ (χ : Form E Ω 2) (T : ℝ), 0 < T → A + T • χ = Z →
      ∀ (q : SmoothRiemannianMetric II Ω) (f : ℝ → C^∞⟮II, Ω; ℝ⟯)
        (g : ℝ → SmoothRiemannianMetric II Ω) (R : Ω → ℝ),
        nativeDiscAffineClockPath q f g R A χ T →
        nativeSmallLeviCutoffs (canonicalFundamentalForm G) ∧
          ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) →
            let μ := riemannianVolumeMeasure II Ω (g t)
            IsFiniteMeasure μ ∧ μ.real univ ≤ H ^ (k + 1) * ν.real univ

open private dd_invariant from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

omit [CompactSpace M] in
private lemma interior_levi (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω]
    (G : SmoothRiemannianMetric II Ω) (hG : CanonicalKahlerPotential.IsKahler G)
    (H : ℝ) (hH : 0 < H) (A : Form E Ω 2)
    (hd : IsSemipositive11 (H • canonicalFundamentalForm G - A))
    (P : C^∞⟮II, Ω; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ P x})
    (hp : ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
      0 ≤ A x e + manifoldDdc J P P.contMDiff x e) :
    nativeSmallLeviCutoffs (canonicalFundamentalForm G) := by
  apply native_levi_cutoffs G hG (-P) H _ hH.le
  · have he := congrArg (fun u : C^∞⟮II, Ω; ℝ⟯ => manifoldDdc J u u.contMDiff) (neg_neg P)
    rw [he]
    constructor
    · intro x v w
      exact congrArg₂ (· + ·) (dd_invariant G hG P x v w)
        (congrArg (H * ·) ((hermitian_reference G hG.1).1 x v w))
    intro x v
    let e := ![v, J x v]
    have hu := hd.2 x v
    rw [sub_eq_add_neg] at hu
    change 0 ≤ H * canonicalFundamentalForm G x e + (-1) * A x e at hu
    change 0 ≤ manifoldDdc J P P.contMDiff x e + H * canonicalFundamentalForm G x e
    have hs : 0 ≤ A x e + manifoldDdc J P P.contMDiff x e := hp x v
    linarith only [hu, hs]
  · intro z
    have he : {x | (-P) x ≤ z} = {x | -z ≤ P x} := by
      ext x
      change -P x ≤ z ↔ -z ≤ P x
      constructor <;> intro hs <;> linarith only [hs]
    rw [he]
    exact hk _

/-- Take the pole at T/2 before selecting the slice. At the slice
only the bound on the singleton proper interval is needed. -/
theorem native_disc_resolution_mass (h : SmoothRiemannianMetric II M) :
    nativeDiscResolutionMassContract h := by
  intro hh C₀ C₁ h₀ h₁
  obtain ⟨H, hH, hu⟩ := native_disc_clock_ambient h hh C₀ C₁ h₀ h₁
  refine ⟨H, hH, ?_⟩
  intro Ω _ A Z G ν k hd χ T hT he q f g R path
  obtain ⟨hG, hν, hbound⟩ := hu Ω
  have hs : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  obtain ⟨P, hk, _, hp⟩ := path.2.2.2.2.2 _ hs
  have cut := interior_levi Ω G hG H hH (A + (T / 2) • χ)
    (hbound χ T hT he _ ⟨hs.1.le, hs.2.le⟩) P hk hp
  refine ⟨cut, ?_⟩
  intro t ht hg μ
  obtain ⟨C, hC⟩ := path.2.2.2.2.1 t t ht.1 le_rfl ht.2
  let U := |C|
  have hU : 0 ≤ U := abs_nonneg _
  have hf (x : Ω) := (hC t ⟨le_rfl, le_rfl⟩ x).trans (le_abs_self C)
  let w : C^∞⟮II, Ω; ℝ⟯ := f t + ⟨fun _ => -U, contMDiff_const⟩
  have hw (x) : w x ∈ Icc (-(2 * U)) 0 := by
    change f t x + -U ∈ Icc (-(2 * U)) 0
    obtain ⟨hl, hr⟩ := abs_le.mp (show |f t x| ≤ U from hf x)
    constructor <;> linarith only [hl, hr]
  have hw' : manifoldDdc J w w.contMDiff = manifoldDdc J (f t) (f t).contMDiff := by
    have ha := manifoldDdc_add J (f t).contMDiff (contMDiff_const (c := -U)) w.contMDiff
    rw [manifoldDdc_const, add_zero] at ha
    exact ha
  apply native_disc_clock_volume (g t) G hg hG hν cut k hd H (2 * U) w hH.le (by positivity) hw
  rw [hw', (path.2.2.2.1 t ht).2, add_sub_add_right_eq_sub]
  exact hbound χ T hT he t ⟨ht.1.le, ht.2.le⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_resolution_mass))

end DifferentialGeometry.PDE.RicciFlow
end
