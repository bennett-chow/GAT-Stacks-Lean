/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorEvolutionOperator
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph

/-! # Coherent bounded native Bochner H1 evolution -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

theorem exists_native_vector_h1_evolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let e := vectorMetricFamilyEnergy q g hb hA
    ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
        ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
          ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
          (∀ t z, vectorL2FamilyMass q g hb t ((P u) t) (j z) = p.toFun t z) ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
              ‖F t ((P u) t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))
 := by
  classical
  intro q g ν pt m f j F e
  obtain ⟨P, A, hA1, hw⟩ := exists_native_vector_evolution S hS hT hKR hKS
    hreg hb hA hR hSc
  choose W hW p hp hd hp0 hva hvp hv0 hId hbound using hw
  have hadd (u w : TensorL2 1 0 q) : W (u + w) = W u + W w := by
    apply Lp.ext
    filter_upwards [hva (u + w), hva u, hva w, Lp.coeFn_add (W u) (W w)]
      with t huvw hu hw hsum
    apply vectorH1ToTensorL2_injective q
    change j (W (u + w) t) = j ((W u + W w) t)
    rw [hsum, Pi.add_apply, map_add, ← hu, ← hw, ← huvw, map_add]
    rfl
  have hsmul (a : ℝ) (u : TensorL2 1 0 q) : W (a • u) = a • W u := by
    apply Lp.ext
    filter_upwards [hva (a • u), hva u, Lp.coeFn_smul a (W u)] with t hau hu hsm
    apply vectorH1ToTensorL2_injective q
    change j (W (a • u) t) = j ((a • W u) t)
    rw [hsm, Pi.smul_apply, map_smul, ← hu, ← hau, map_smul]
    rfl
  let Qlin : TensorL2 1 0 q →ₗ[ℝ] timeL2 (TensorH1Compl q 1 0) T := {
    toFun := W
    map_add' := hadd
    map_smul' := hsmul }
  have hnorm (u : TensorL2 1 0 q) : ‖Qlin u‖ ≤ Real.sqrt A * ‖u‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hA1)]
    exact hW u
  let Q := Qlin.mkContinuous (Real.sqrt A) hnorm
  exact ⟨P, Q, A, hA1, fun u => ⟨hW u, p u, hp u, hd u, hp0 u, hva u, hvp u,
    hv0 u, hId u, hbound u⟩⟩

end DifferentialGeometry.PDE.RicciFlow
