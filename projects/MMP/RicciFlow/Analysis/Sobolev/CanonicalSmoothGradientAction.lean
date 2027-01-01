/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalCompactRealization
import RicciFlow.Geometry.Flow.RicciFlow.CanonicalAmbientAdjoint
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalGlobalGradientAction

/-! # Identify the moving covariant gradient of the ambient smooth quotient -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Squared Hilbert-Schmidt norm of the actual Levi-Civita derivative. -/
def ambientGradientSquare (g : SmoothRiemannianMetric I M)
    (X : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  let D := ((LeviCivita g).toFun X x).toLinearMap
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner D D

/-- Recover the classical moving gradient on the nonzero region of an observation. -/
def ambientGradientObservationContract (q g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (U : TopologicalSpace.Opens M) [SigmaCompactSpace U],
    let qU := q.restrictOpen U
    let gU := g.restrictOpen U
    ∀ {C B : ℝ} (hb : MetricUniformEquivalentOn (univ : Set U) qU gU C)
      (hA : VectorConnectionBound qU gU B)
      (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (Y : ∀ x : U, TangentSpace I x) (u : TensorL2 1 0 qU),
      compactVectorRealization qU u Y →
      ∀ (f : U → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f), HasCompactSupport f →
      ∀ (A : ℝ) (h : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (a : TensorH1Compl qU 1 0),
      TensorH1ComplToTensorL2 qU 1 0 a = vectorL2Mul qU f hf A h ha u →
      ∀ (R : U → ℝ) (G θ : M → ℝ),
      (R =ᵐ[riemannianVolumeMeasure I U gU]
        (TensorPhysicalNorm.exists_unique_physical_tensor11_norm gU).choose
          (tensorCovGradL2Compl gU 1 0 (vectorH1MetricEquiv qU gU hb hA a))) →
      ((fun x => |θ x| * G x) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => |θ x| * (Subtype.val : U → M).extend R 0 x) →
      (∀ x, θ x ≠ 0 → x ∈ U) →
      (∀ x : U, θ x ≠ 0 → ∀ᶠ y in 𝓝 x, f y • Y y = X (y : M)) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, θ x ≠ 0 → G x ^ 2 = ambientGradientSquare g X x

/-- Countably many observations identify the gradient on almost every entire slice. -/
def ambientGradientExhaustionContract (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ) : Prop :=
  ∀ (X : ℝ → ∀ x : M, TangentSpace I x) (G : ℝ × M → ℝ),
    (∀ (V : AdjointCarrier M) (χ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ (V.val : Set M) →
      ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ →
      (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
      ∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
        θ x ≠ 0 → G (r, x) ^ 2 = ambientGradientSquare (g r) (X r) x) →
    ∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      G (r, x) ^ 2 = ambientGradientSquare (g r) (X r) x

open private restrict_cov from RicciFlow.Geometry.Flow.RicciFlow.CanonicalAmbientAdjoint
open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy
open private gradient_norm_core from RicciFlow.Analysis.Sobolev.VectorGradientPhysicalLocality
open private volume_ac from RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime
open private rawExtension_congr_ae from RicciFlow.Analysis.Integration.L2.ScalarOpenExtension

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma gradient_on_open (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (P : compactlySupportedSmoothTangentSections (I := I) (M := U)) (x : U)
    (hp : ∀ᶠ y in 𝓝 x, P.val y = X (y : M)) :
    coreEnergy (g.restrictOpen U) P P x = ambientGradientSquare g X (x : M) := by
  let Z := restrictOpenTangentSection U X
  have he : P.val =ᶠ[𝓝 x] Z := by
    filter_upwards [hp] with y hy
    exact hy.trans (restrictOpenTangentSection_apply U X y).symm
  have hd := (LeviCivita (g.restrictOpen U)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    P.val.mdifferentiableAt Z.mdifferentiableAt univ_mem he
  have hZ : (⇑Z) = (fun y : U => X (y : M)) :=
    funext (restrictOpenTangentSection_apply U X)
  have hD : ((LeviCivita (g.restrictOpen U)).toFun P.val x).toLinearMap =
      ((LeviCivita g).toFun X (x : M)).toLinearMap := by
    rw [hd, hZ]
    ext v
    exact restrict_cov g U X x v
  dsimp only [coreEnergy, ambientGradientSquare]
  rw [hD]
  rfl

/-- Identify an observed moving gradient of a completed localization on the ambient manifold. -/
theorem ambient_gradient_observation (q g : SmoothRiemannianMetric I M) :
    ambientGradientObservationContract q g := by
  intro U inst qU gU C B hb hA X Y u hY f hf hc A h ha a hval R G θ hR hG hθ hnear
  obtain ⟨P, hP, he⟩ := hY f hf hc A h ha
  have hid : a = smoothToTensorH1Compl qU 1 0 ⟨compactTangentTensorEquiv qU P⟩ := by
    apply vectorH1ToTensorL2_injective qU
    rw [hval, he, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  rw [hid, vectorH1MetricEquiv_core] at hR
  have hl := rawExtension_congr_ae g U (hR.trans (gradient_norm_core gU P))
  filter_upwards [(volume_ac g q).ae_eq hG, hl] with x hx hy
  intro hn
  let y : U := ⟨x, hθ x hn⟩
  have hg : G x = Real.sqrt (coreEnergy gU P P y) := by
    refine (mul_left_cancel₀ (abs_ne_zero.mpr hn) hx).trans (hy.trans ?_)
    exact Subtype.val_injective.extend_apply (fun z => Real.sqrt (coreEnergy gU P P z))
      (0 : M → ℝ) y
  have hp : ∀ᶠ z in 𝓝 y, P.val z = X (z : M) := by
    filter_upwards [hnear y hn] with z hz
    exact (hP z).trans hz
  rw [hg, Real.sq_sqrt ((MetricFiberData.hom _ _).inner_nonneg _)]
  exact gradient_on_open g U X P y hp

omit [I.Boundaryless] in
/-- The common exceptional set can be chosen by the countable compact exhaustion. -/
theorem ambient_gradient_exhaustion (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ) :
    ambientGradientExhaustionContract g T := by
  intro X G h
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  choose η hη hcη hsη _ hnη using fun n =>
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  let V : ℕ → AdjointCarrier M := fun n => ⟨⟨interior (K (n + 2)), isOpen_interior⟩,
    (K.isCompact (n + 2)).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact (n + 2)).isClosed)⟩
  have hall (n : ℕ) := h (V n) (η (n + 1)) (hη _) (hcη _) (hsη _) (η n) (hη n)
    (fun x hx => (eventually_nhdsSet_iff_forall.mp (hnη (n + 1))) x
      (interior_subset (hsη n hx)))
  filter_upwards [ae_all_iff.mpr hall] with r hr
  filter_upwards [ae_all_iff.mpr hr] with x hx
  obtain ⟨n, hn⟩ := K.exists_mem x
  have he : η n x = 1 := ((eventually_nhdsSet_iff_forall.mp (hnη n)) x hn).self_of_nhds
  exact hx n (by rw [he]; exact one_ne_zero)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
