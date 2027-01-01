/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScorePair
import OriginalScoreGreenSources

/-! # Physical score bounds on the pair of sampled coordinates -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Two bounds on one row. The inputs are the scaled variance
estimates and the actual unscaled covariant and soliton energies. -/
def nativePairedScoresContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    Integrable (normGradSqFun g (fun x => Real.log (ρ x))) ν →
    CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    ∀ (q w : ℝ) (u v : Sc), 0 < q →
      let V := gradG g u
      let H := nativeQuarterTurn V
      let X := fun x => (u x - w) / Real.sqrt q
      let Y := fun x => v x / Real.sqrt q
      let Z := fun x => gradFun g v x - H x
      let A := frobeniusSqGradVector g V
      let S := nativeSolitonSquare g ρ q
      let err := fun x => g.inner x (Z x) (Z x)
      (∀ x, normGradSqFun g u x ≤ 1) →
      Integrable A ν → Integrable S ν →
      Integrable (normGradSqFun g u) ν → Integrable (normGradSqFun g v) ν →
      Integrable (fun x => X x ^ 2) ν → Integrable (fun x => Y x ^ 2) ν →
      (∫ x, X x ^ 2 ∂ν) ≤ 2 * (∫ x, normGradSqFun g u x ∂ν) →
      (∫ x, Y x ^ 2 ∂ν) ≤ 2 * (∫ x, normGradSqFun g v x ∂ν) →
      let C := q * ((∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν))
      let r := fun x => Real.sqrt q * nativeRowDiv g ρ V x + X x / 2
      let t := fun x => Real.sqrt q * nativeRowDiv g ρ H x + Y x / 2
      Integrable (fun x => r x ^ 2) ν ∧ Integrable (fun x => t x ^ 2) ν ∧
        (∫ x, r x ^ 2 ∂ν) ≤ C ∧ (∫ x, t x ^ 2 ∂ν) ≤ C + (∫ x, err x ∂ν) / 2

/-- The longitudinal mismatch vanishes identically. The rotated score
uses the actual transverse mismatch and the very same soliton square. -/
theorem native_paired_scores (g : Met) : nativePairedScoresContract g := by
  unfold nativePairedScoresContract
  intro μ ρ k hp he hc ν hν hF hg hclosed q w u v hq V H X Y Z A S err hu ha hs
    hgu hgv hx hy hvx hvy C r t
  obtain ⟨hH, _, hA, hshift⟩ := native_score_pair g hg hclosed V
  have hu' : ∀ x, g.inner x (V x) (V x) ≤ 1 := hu
  have hh (x : M) : g.inner x (H x) (H x) ≤ 1 := (hH x).1.trans_le (hu' x)
  have ha' : Integrable (frobeniusSqGradVector g H) ν := by
    exact hA.symm ▸ (show Integrable (frobeniusSqGradVector g V) ν from ha)
  obtain ⟨f, hf, hd, hi, hpf⟩ := hshift ν q w u hq hx hvx
  have hf' (x : M) : gradFun g f x = V x := congrArg (fun W : Vec => W x) hd
  have hj : normGradSqFun g f = normGradSqFun g u := by
    funext x
    rw [normGradSqFun_def, hf' x]
    rfl
  obtain ⟨_, hr, hbr⟩ := native_coordinate_score g ρ k hp he hc hν hF
    V q hq hu' ha hs f hi (hj.symm ▸ hgu) hpf
  have htv : (fun x => (v x - 0) / Real.sqrt q) = Y := by funext x; rw [sub_zero]
  obtain ⟨f', heq, _, hi', hpf'⟩ := hshift ν q 0 v hq (by rw [htv]; exact hy)
    (by rw [htv]; exact hvy)
  have eqv : f' = v := by ext x; rw [heq, sub_zero]
  subst f'
  obtain ⟨_, ht, hbt⟩ := native_coordinate_score g ρ k hp he hc hν hF
    H q hq hh ha' hs v hi' hgv hpf'
  change _ ≤ q * ((∫ x, frobeniusSqGradVector g (nativeQuarterTurn V) x ∂ν) + _) + _ at hbt
  rw [hA] at hbt
  have hz (x : M) : g.inner x (gradFun g f x - V x) (gradFun g f x - V x) = 0 := by
    rw [hf' x, sub_self, map_zero]
  simp only [hf, hz, integral_zero, zero_div, add_zero] at hr hbr
  exact ⟨hr, ht, hbr, hbt⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_paired_scores))

end DifferentialGeometry.PDE.RicciFlow
end
