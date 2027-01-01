/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarL2MassVariation
import RicciFlow.Analysis.Sobolev.ScalarFiniteEvolution
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition
import DifferentialGeometry.Analysis.ODE.Flow.ClosedInterval

/-! # Finite scalar adjoint and its original moving-mass derivative -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow

section Finite
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

private def matrixEntry (i j : Fin (Module.finrank ℝ W)) : W →L[ℝ] W →L[ℝ] ℝ :=
  (innerSL ℝ (stdOrthonormalBasis ℝ W i)).smulRight
    (innerSL ℝ (stdOrthonormalBasis ℝ W j))

private lemma reconstruct (B : W →L[ℝ] W →L[ℝ] ℝ) :
    (∑ i, ∑ j, B (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j) •
      matrixEntry i j) = B := by
  let b := stdOrthonormalBasis ℝ W
  ext u v
  conv_rhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
  simp only [sum_apply, smul_apply, matrixEntry, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [b]
  ring

private lemma finite_mass_derivative (m : ℝ → W →L[ℝ] W →L[ℝ] ℝ)
    (R : W →L[ℝ] W →L[ℝ] ℝ) {K : Set ℝ} {t : ℝ}
    (hd : ∀ u v, HasDerivWithinAt (fun r => m r u v) (R u v) K t) :
    HasDerivWithinAt m R K t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hd (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)).smul_const
        (matrixEntry i j)))
  simpa only [reconstruct] using h

private lemma finite_continuity {P : Type*} [TopologicalSpace P]
    (B : P → W →L[ℝ] W →L[ℝ] ℝ)
    (hc : ∀ u v, Continuous (fun t => B t u v)) : Continuous B :=
  continuous_clm_apply.mpr fun u => continuous_clm_apply.mpr (hc u)

private lemma evolution_from_inverse {T : ℝ} (hT : 0 < T)
    (m a : Icc (0 : ℝ) T → W →L[ℝ] W →L[ℝ] ℝ)
    (Q : Icc (0 : ℝ) T → W ≃L[ℝ] W)
    (hQ : Continuous (fun t => (Q t).symm.toContinuousLinearMap))
    (ha : Continuous a) (hp : ∀ t u v, ⟪Q t u, v⟫_ℝ = m t u v) (v₀ : W) :
    let pt := projIcc 0 T hT.le
    ∃ γ : ℝ → W, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∃ w : W,
        HasDerivWithinAt γ w (Icc (0 : ℝ) T) t ∧
        ∀ v, m (pt t) w v + a (pt t) (γ t) v = 0 := by
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  intro pt
  let A : Icc (0 : ℝ) T → W →L[ℝ] W := fun t =>
    (Q t).symm.toContinuousLinearMap.comp (InnerProductSpace.continuousLinearMapOfBilin (a t))
  have hA : Continuous A := by
    exact hQ.clm_comp (continuous_const.clm_comp ha)
  have hs (t : Icc (0 : ℝ) T) (u v : W) : m t (A t u) v = a t u v := by
    rw [← hp]
    change ⟪Q t ((Q t).symm _), v⟫_ℝ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
  obtain ⟨γ, hγ0, hγ⟩ := DifferentialGeometry.Analysis.ODE.Flow.exists_linear_ode_solution_on_Icc
    (A := fun t => -A (pt t)) (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩)
    (hA.comp continuous_projIcc).neg.continuousOn v₀
  refine ⟨γ, hγ0, fun t ht => (hγ t ht).continuousWithinAt, ?_⟩
  intro t ht
  refine ⟨-A (pt t) (γ t), hγ t ht, ?_⟩
  intro v
  simp only [map_neg, neg_apply, hs, neg_add_cancel]

omit [FiniteDimensional ℝ W] in
private lemma cancellation {K : Set ℝ} {t : ℝ}
    (m : ℝ → W →L[ℝ] W →L[ℝ] ℝ) (R a : W →L[ℝ] W →L[ℝ] ℝ)
    (hm : HasDerivWithinAt m R K t) {γ : ℝ → W} {w : W}
    (hγ : HasDerivWithinAt γ w K t)
    (hs : ∀ v, m t w v + a (γ t) v + R (γ t) v = 0)
    (hsymm : ∀ u v, m t u v = m t v u) :
    (∀ v, HasDerivWithinAt (fun r => m r (γ r) v) (-a (γ t) v) K t) ∧
    HasDerivWithinAt (fun r => m r (γ r) (γ r))
      (-2 * a (γ t) (γ t) - R (γ t) (γ t)) K t := by
  refine ⟨?_, ?_⟩
  · intro v
    have hd := (hm.clm_apply hγ).clm_apply (hasDerivWithinAt_const t K v)
    have he : R (γ t) v + m t w v = -a (γ t) v := by linarith [hs v]
    simpa only [map_zero, add_apply, add_zero, he] using hd
  · have hd := (hm.clm_apply hγ).clm_apply hγ
    have he : R (γ t) (γ t) + m t w (γ t) + m t (γ t) w =
        -2 * a (γ t) (γ t) - R (γ t) (γ t) := by
      rw [hsymm (γ t) w]
      linarith [hs (γ t)]
    simpa only [add_apply, he] using hd
end Finite

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- The original reversed scalar equation has a finite evolution
and exact mass-dual cancellation. -/
theorem exists_reversed_scalarGalerkin_mass_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (J : W →L[ℝ] TensorH1Compl (S.family.metric c) 0 0)
    (hJ : Function.Injective J) (v₀ : W) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    ∃ γ : ℝ → W, γ 0 = v₀ ∧ ContinuousOn γ K ∧
      ∀ (t : ℝ) (_ht : t ∈ K), ∃ w : W,
        HasDerivWithinAt γ w K t ∧
        (∀ v : W,
          Integrable (fun x => metricScalarAt (g t) x * (j (J (γ t)) x * j (J v) x))
            (riemannianVolumeMeasure I M (g t)) ∧
          m (pt t) (J w) (J v) + e (pt t) (J (γ t)) (J v) +
            (∫ x, metricScalarAt (g t) x * (j (J (γ t)) x * j (J v) x)
              ∂riemannianVolumeMeasure I M (g t)) = 0) ∧
        (∀ v : W,
          HasDerivWithinAt (fun r => m (pt r) (J (γ r)) (J v))
            (-e (pt t) (J (γ t)) (J v)) K t) ∧
        HasDerivWithinAt (fun r => m (pt r) (J (γ r)) (J (γ r)))
          (-2 * e (pt t) (J (γ t)) (J (γ t)) -
            (∫ x, metricScalarAt (g t) x * (j (J (γ t)) x * j (J (γ t)) x)
              ∂riemannianVolumeMeasure I M (g t))) K t := by
  intro q g K pt m e j
  let Drev : RealTimeInterval :=
    { carrier := {t : ℝ | c - t ∈ D.carrier}
      regular := {t : ℝ | c - t ∈ D.regular}
      initial := c - D.initial
      initial_mem := by
        change c - (c - D.initial) ∈ D.carrier
        simpa only [sub_sub_cancel] using D.initial_mem
      regular_subset := fun _ ht => D.regular_subset ht
      regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
      regular_mem_nhds := by
        intro t ht
        exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ht) (fun _ ht => ht)
  obtain ⟨R, hR, hcompat, hRc, _hftc, hRd, _hb⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  let JL := j.comp J
  let mf : K → W →L[ℝ] W →L[ℝ] ℝ := fun t => (m t).bilinearComp J J
  let ef : K → W →L[ℝ] W →L[ℝ] ℝ := fun t => (e t).bilinearComp J J
  let rf : K → W →L[ℝ] W →L[ℝ] ℝ := fun t => (R t).bilinearComp JL JL
  have hec : Continuous ef := by
    apply finite_continuity
    intro u v
    exact (scalarMetricFamilyForms_continuous q hg hreg hb).2.comp
      (f := fun t : K => (t, (J u, J v)))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hrc : Continuous rf := by
    apply finite_continuity
    intro u v
    exact hRc.comp (f := fun t : K => (t, (JL u, JL v)))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  let Q := scalarFiniteMassEquiv q g hb J hJ
  have hQc := (scalarFiniteEvolution_continuous q hg hreg hb J hJ).2.1
  have hpair (t : K) (u v : W) : ⟪Q t u, v⟫_ℝ = mf t u v :=
    scalarFiniteMassMap_pair q g hb J t u v
  obtain ⟨γ, hγ0, hγc, hγ⟩ := evolution_from_inverse hT mf (ef + rf) Q hQc (hec.add hrc)
    hpair v₀
  refine ⟨γ, hγ0, hγc, ?_⟩
  intro t ht
  obtain ⟨w, hw, heq⟩ := hγ t ht
  have hm : HasDerivWithinAt (fun r => mf (pt r)) (rf (pt t)) K t := by
    apply finite_mass_derivative
    intro u v
    have hd := hRd (JL u) (JL v) t ht
    have he : (fun r => scalarL2MetricFamilyMass q g hb (pt r) (JL u) (JL v)) =
        (fun r => mf (pt r) u v) := by
      funext r
      exact hcompat (pt r) (J u) (J v)
    change HasDerivWithinAt (fun r => scalarL2MetricFamilyMass q g hb (pt r) (JL u) (JL v))
      (R ⟨t, ht⟩ (JL u) (JL v)) K t at hd
    rw [he] at hd
    simpa only [rf, ContinuousLinearMap.bilinearComp_apply, pt,
      projIcc_of_mem hT.le ht] using hd
  have heq' (v : W) : mf (pt t) w v + ef (pt t) (γ t) v + rf (pt t) (γ t) v = 0 := by
    simpa only [Pi.add_apply, add_apply, ← add_assoc] using heq v
  have hsymm (u v : W) : mf (pt t) u v = mf (pt t) v u :=
    (scalarMetricFamilyForms_symm q g hb (pt t) (J u) (J v)).1
  have hcancel := cancellation (fun r => mf (pt r)) (rf (pt t)) (ef (pt t)) hm hw heq' hsymm
  have hrate (v : W) := hR (⟨t, ht⟩ : K) (JL (γ t)) (JL v)
  have hrateEq (v : W) : rf (pt t) (γ t) v =
      ∫ x, metricScalarAt (g t) x * (j (J (γ t)) x * j (J v) x)
        ∂riemannianVolumeMeasure I M (g t) := by
    simpa only [rf, JL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      pt, projIcc_of_mem hT.le ht] using (hrate v).2
  refine ⟨w, hw, ?_, hcancel.1, ?_⟩
  · intro v
    refine ⟨(hrate v).1, ?_⟩
    rw [← hrateEq]
    exact heq' v
  · simpa only [hrateEq, mf, ef, ContinuousLinearMap.bilinearComp_apply] using hcancel.2

end DifferentialGeometry.PDE.RicciFlow
