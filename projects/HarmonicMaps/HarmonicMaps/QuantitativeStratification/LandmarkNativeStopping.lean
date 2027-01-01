/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SignedDistanceCoordinates
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Topology.MetricSpace.WitnessRadiusEnvelope

/-! # Native stopping certificates in one literal landmark coordinate system

Source: working2026-10-30-v208, Chapter9, native geometric cutoff.

The coordinate map is evaluated only at actual original-source candidate
centers. Envelope query points need not represent physical centers. All scores
use the retained native chart and original weak map, while the lower energy
bound uses the original corrected intrinsic energy and one fixed baseline.
Only the existing witness-radius envelope is used. No fallback localization,
assigned-plane coherence, initial family or inverse outside a chart is assumed.
-/

open Bundle Manifold Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A genuine original center, the same retained normal chart and gradient
pairing, persistent native scores on the closed upper window, and one fixed
original-energy baseline. The coordinate is literal, not an arbitrary inverse.
The native realization and pairing do not depend on the stopping radius. -/
def landmarkNativeGoodRadius
    (g : SmoothRiemannianMetric I M) (p₀ p : M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (a lam ρ S K : ℝ) (k : ℕ) (δ ε Mbase : ℝ)
    {u : U → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
    (Ψ : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
        x.val ∈ riemannianBallOf g p
          (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))} →
      PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hv : ∀ x j, DeGiorgi.MemW1pWitness 2
      (fun z => u (Ψ x z) j) (Ψ x).source) (z : E) (q : ℝ) : Prop :=
  ∃ x : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
      x.val ∈ riemannianBallOf g p
        (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))},
    z = lam⁻¹ • signedSquaredDistanceCoordinates g p a x.val.val ∧
    (Ψ x).source = ball (0 : E) (2 * ρ) ∧
    (Ψ x).target = Subtype.val ⁻¹' riemannianBallOf g x.val.val (2 * ρ) ∧
    (∀ v ∈ (Ψ x).source, (Ψ x v : M) = framedExpMap g x.val.val v) ∧
    (∀ j v i, (hv x j).weakGrad v i = (g.restrictOpen U).inner (Ψ x v)
      ((hu j).weakGrad (Ψ x v))
        (mfderiv 𝓘(ℝ, E) I (Ψ x) v (EuclideanSpace.single i 1))) ∧
    (∀ σ : ℝ, q / 2 ≤ σ → σ ≤ S → ball (0 : E) (lam * σ) ⊆ (Ψ x).source →
      DeGiorgi.IsQuantitativelySymmetric (hv x) k δ 0 (lam * σ) ∧
        ¬ DeGiorgi.IsQuantitativelySymmetric (hv x) (k + 1) ε 0 (lam * σ)) ∧
    Mbase - δ ≤ correctedIntrinsicDirichletEnergy hu x.val K (lam * q)

/-- Original stationarity gives radius monotonicity of the actual native
predicate. The existing geometric envelope then gives a global cutoff and
strict witnesses at actual candidate centers. It is not necessary for the
query point to lie in the coordinate image or in the original unit ball. -/
theorem landmark_native_stopping_envelope [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p₀ p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2)
    (a lam : ℝ) (hlam : 0 < lam) (k : ℕ) (δ ε Mbase : ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ Ψ : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
        x.val ∈ riemannianBallOf g p
          (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))} →
      PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (hv : ∀ x j, DeGiorgi.MemW1pWitness 2
        (fun z => u (Ψ x z) j) (Ψ x).source),
      IsIntrinsicDomainStationary hu →
      ∀ R S : ℝ, 0 < R → R ≤ 2 * S → lam * R ≤ ρ → lam * S ≤ ρ →
      let Good := landmarkNativeGoodRadius g p₀ p U a lam ρ S K k δ ε Mbase hu Ψ hv
      (∀ z, MonotoneOn (Good z) (Ioc 0 R)) ∧
      ∀ F : Set E,
        let c := witnessRadiusEnvelope (1 / 2) R Good F
        LipschitzWith 2 c ∧
        (∀ y, 0 ≤ c y ∧ c y ≤ max R (2 * infDist y F)) ∧
        (∀ y, min R (c y) = truncatedWitnessRadius (1 / 2) R Good y) ∧
        ∀ y r, c y < r → r ≤ R →
          0 < r ∧ lam * r ≤ ρ ∧ r / 2 ≤ S ∧
          ∃ x : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
              x.val ∈ riemannianBallOf g p
                (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))},
            dist (lam⁻¹ • signedSquaredDistanceCoordinates g p a x.val.val) y < r / 2 ∧
            (Ψ x).source = ball (0 : E) (2 * ρ) ∧
            (Ψ x).target = Subtype.val ⁻¹' riemannianBallOf g x.val.val (2 * ρ) ∧
            (∀ v ∈ (Ψ x).source, (Ψ x v : M) = framedExpMap g x.val.val v) ∧
            (∀ j v i, (hv x j).weakGrad v i = (g.restrictOpen U).inner (Ψ x v)
              ((hu j).weakGrad (Ψ x v))
                (mfderiv 𝓘(ℝ, E) I (Ψ x) v (EuclideanSpace.single i 1))) ∧
            (∀ σ : ℝ, r / 2 ≤ σ → σ ≤ S →
              0 < lam * σ ∧ ball (0 : E) (lam * σ) ⊆ (Ψ x).source ∧
              DeGiorgi.IsQuantitativelySymmetric (hv x) k δ 0 (lam * σ) ∧
                ¬ DeGiorgi.IsQuantitativelySymmetric (hv x) (k + 1) ε 0 (lam * σ)) ∧
            Mbase - δ ≤ correctedIntrinsicDirichletEnergy hu x.val K (lam * r) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Ψ n u hu hv hstationary R S hR hRS hcap hupper
  let Good := landmarkNativeGoodRadius g p₀ p U a lam ρ S K k δ ε Mbase hu Ψ hv
  have hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R) := by
    intro z q hq r hr hqr hg
    rcases hg with ⟨x, hz, hsrc, htgt, hval, hgrad, hband, he⟩
    refine ⟨x, hz, hsrc, htgt, hval, hgrad, ?_, ?_⟩
    · intro σ hσ hσS hsource
      exact hband σ (by linarith only [hqr, hσ]) hσS hsource
    · have hx : x.val.val ∈ riemannianBallOf g p₀ (3 / 2) :=
        riemannianBallOf_mono g p₀ (by norm_num) x.property.1
      have hm :=
        monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
          g p₀ U hBU hK hι hinj hsec hstationary x.val hx
      have hqρ : lam * q ≤ ρ :=
        (mul_le_mul_of_nonneg_left hq.2 hlam.le).trans hcap
      have hrρ : lam * r ≤ ρ :=
        (mul_le_mul_of_nonneg_left hr.2 hlam.le).trans hcap
      exact he.trans (hm ⟨mul_pos hlam hq.1, hqρ⟩ ⟨mul_pos hlam hr.1, hrρ⟩
        (mul_le_mul_of_nonneg_left hqr hlam.le))
  refine ⟨hmono, ?_⟩
  intro F
  let c := witnessRadiusEnvelope (1 / 2) R Good F
  have hnonneg (y : E) : 0 ≤ c y := witnessRadiusEnvelope_nonneg _ _ _ _ _
  have hρ : 0 < ρ := (mul_pos hlam hR).trans_le hcap
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlip := lipschitzWith_witnessRadiusEnvelope (1 / 2) R Good F
    have hhalf : (1 / 2 : ℝ≥0)⁻¹ = 2 := by norm_num
    simpa only [hhalf] using hlip
  · intro y
    refine ⟨hnonneg y, ?_⟩
    have hf := witnessRadiusEnvelope_le_fallback (1 / 2) R Good F y
    simpa only [Good, ρ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      NNReal.coe_inv, one_div, inv_inv] using hf
  · intro y
    exact min_witnessRadiusEnvelope (1 / 2) (by norm_num) hR.le Good hmono F y
  · intro y r hcr hrR
    have hr : 0 < r := (hnonneg y).trans_lt hcr
    have hrρ : lam * r ≤ ρ :=
      (mul_le_mul_of_nonneg_left hrR hlam.le).trans hcap
    refine ⟨hr, hrρ, by linarith only [hrR, hRS], ?_⟩
    obtain ⟨z, hzy, hg⟩ := exists_witness_of_witnessRadiusEnvelope_lt
      (1 / 2) (by norm_num) R Good hmono F hcr hrR
    rcases hg with ⟨x, hz, hsrc, htgt, hval, hgrad, hband, he⟩
    refine ⟨x, ?_, hsrc, htgt, hval, hgrad, ?_, he⟩
    · rw [hz] at hzy
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        div_mul_eq_mul_div, one_mul] using hzy
    · intro σ hσ hσS
      have hσpos : 0 < σ := by linarith only [hr, hσ]
      have hσρ : lam * σ ≤ ρ :=
        (mul_le_mul_of_nonneg_left hσS hlam.le).trans hupper
      have hsource : ball (0 : E) (lam * σ) ⊆ (Ψ x).source := by
        rw [hsrc]
        exact ball_subset_ball (hσρ.trans (by linarith only [hρ]))
      exact ⟨mul_pos hlam hσpos, hsource, hband σ hσ hσS hsource⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
