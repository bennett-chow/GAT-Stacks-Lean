/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinWeakIdentity

/-!
# Variable finite trial tests for native vector Galerkin solutions

Actual finite solutions satisfy the moving physical pairing identity for arbitrary
C¹ trial paths. All spatial domains, both orientations of time intervals, and
vanishing endpoints are retained. No infinite-dimensional evolution is asserted.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]


/-- The physical variable-test conclusion on the closed slab. The solution needs a
right derivative only before its final endpoint. -/
def VectorGalerkinVariableTestStatement (S : SolutionOn (I := I) (M := M) D)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (c T : ℝ) (γ : ℝ → V) : Prop :=
  ∀ β β' : ℝ → V, ContinuousOn β (Icc (0 : ℝ) T) →
    ContinuousOn β' (Icc (0 : ℝ) T) →
    (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (β' t) (Icc (0 : ℝ) T) t) →
    let g := fun t => S.family.metric (c - t)
    let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) (β t)
    let q := fun t => vectorGalerkinMass (g t) J hJ (γ t) (β' t)
    let H := fun t => vectorDirichletForm (g t) J hJ (γ t) (β t)
    let R := fun t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J (β t) x)
      ∂riemannianVolumeMeasure I M (g t)
    (∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x => (g t).inner x (J (γ t) x) (J (β t) x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (g t).inner x (J (γ t) x) (J (β' t) x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
        (tangentMetricData (g t) x).metric).inner
        ((LeviCivita (g t)).toFun (J (γ t)) x).toLinearMap
        ((LeviCivita (g t)).toFun (J (β t)) x).toLinearMap)
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => ricciTensor (g t) x (J (γ t) x) (J (β t) x))
        (riemannianVolumeMeasure I M (g t))) ∧
    ContinuousOn m (Icc (0 : ℝ) T) ∧ ContinuousOn q (Icc (0 : ℝ) T) ∧
    ContinuousOn H (Icc (0 : ℝ) T) ∧ ContinuousOn R (Icc (0 : ℝ) T) ∧
    (∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt m (q t + R t - H t) (Icc (0 : ℝ) T) t) ∧
    (∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
      IntervalIntegrable q volume a b ∧ IntervalIntegrable H volume a b ∧
      IntervalIntegrable R volume a b ∧
      m b - m a = ∫ t in a..b, q t + R t - H t) ∧
    (β 0 = 0 → β T = 0 →
      (∫ t in (0 : ℝ)..T, q t) = ∫ t in (0 : ℝ)..T, H t - R t)

private def ricciTestLinear (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (u : V)
    (h : ∀ v, Integrable (fun x => ricciTensor g x (J u x) (J v x))
      (riemannianVolumeMeasure I M g)) : V →ₗ[ℝ] ℝ where
  toFun v := ∫ x, ricciTensor g x (J u x) (J v x) ∂riemannianVolumeMeasure I M g
  map_add' v w := by
    simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add]
    exact integral_add (h v) (h w)
  map_smul' a v := by
    simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
      smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

omit [FiniteDimensional ℝ V] in
private theorem linear_apply_basis (L : V →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (v : V) :
    L v = ∑ i, b.repr v i * L (b i) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg L (b.sum_repr v)).symm

/-- The physical finite equation implies the complete variable C¹ test identity,
including arbitrary ordered, reversed and zero-length subintervals. -/
theorem IsReversedVectorGalerkinOn.variable_test_identity
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)}
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {γ : ℝ → V} (hγ : IsReversedVectorGalerkinOn S J hJ c T γ) :
    VectorGalerkinVariableTestStatement S J hJ c T γ := by
  intro β β' hβ hβ' hβd
  dsimp only
  let g := fun t => S.family.metric (c - t)
  let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) (β t)
  let q := fun t => vectorGalerkinMass (g t) J hJ (γ t) (β' t)
  let H := fun t => vectorDirichletForm (g t) J hJ (γ t) (β t)
  let R := fun t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J (β t) x)
    ∂riemannianVolumeMeasure I M (g t)
  have hw := fun z : V => hγ.weak_identity hS hT hreg z
  have hdR t (ht : t ∈ Icc (0 : ℝ) T) (z : V) :
      Integrable (fun x => ricciTensor (g t) x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) := ((hw z).1 t ht).2.2.1
  let b := Module.finBasis ℝ V
  let a := fun i t => b.repr (β t) i
  let a' := fun i t => b.repr (β' t) i
  let m₀ := fun i t => vectorGalerkinMass (g t) J hJ (γ t) (b i)
  let H₀ := fun i t => vectorDirichletForm (g t) J hJ (γ t) (b i)
  let R₀ := fun i t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J (b i) x)
    ∂riemannianVolumeMeasure I M (g t)
  have hmexp t : m t = ∑ i, a i t * m₀ i t :=
    linear_apply_basis (vectorGalerkinMass (g t) J hJ (γ t)).toLinearMap b (β t)
  have hqexp t : q t = ∑ i, a' i t * m₀ i t :=
    linear_apply_basis (vectorGalerkinMass (g t) J hJ (γ t)).toLinearMap b (β' t)
  have hHexp t : H t = ∑ i, a i t * H₀ i t :=
    linear_apply_basis (vectorDirichletForm (g t) J hJ (γ t)).toLinearMap b (β t)
  have hRexp t (ht : t ∈ Icc (0 : ℝ) T) : R t = ∑ i, a i t * R₀ i t :=
    linear_apply_basis (ricciTestLinear (g t) J (γ t) (hdR t ht)) b (β t)
  have ha i : ContinuousOn (a i) (Icc (0 : ℝ) T) :=
    (b.coord i).toContinuousLinearMap.continuous.comp_continuousOn hβ
  have had i t (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (a i) (a' i t) (Icc (0 : ℝ) T) t :=
    (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hβd t ht)
  have hm : ContinuousOn m (Icc (0 : ℝ) T) := by
    have hf := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      hγ.1).clm_apply hβ
  have hq : ContinuousOn q (Icc (0 : ℝ) T) := by
    have hf := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      hγ.1).clm_apply hβ'
  have hH : ContinuousOn H (Icc (0 : ℝ) T) := by
    have hf := vectorDirichletForm_continuousOn hS.smoothMetric
      (K := D.regular) Subset.rfl J hJ
    exact ((hf.comp (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      hγ.1).clm_apply hβ
  have hR : ContinuousOn R (Icc (0 : ℝ) T) := by
    have hc : ContinuousOn (fun t => ∑ i, a i t * R₀ i t) (Icc (0 : ℝ) T) :=
      continuousOn_finsetSum _ fun i _ => (ha i).mul (hw (b i)).2.2.2.1
    exact hc.congr fun t ht => hRexp t ht
  have hd : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt m (q t + R t - H t) (Icc (0 : ℝ) T) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have hm₀ i : HasDerivWithinAt (m₀ i) (R₀ i t - H₀ i t) (Icc (0 : ℝ) T) t :=
      (hγ.hasDerivWithinAt_mass_pairing hS ht (hreg t ht') (b i)).mono Icc_subset_Ici_self
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun i _ => (had i t ht').mul (hm₀ i))
    have hf : (fun s => ∑ i, a i s * m₀ i s) = m := funext fun s => (hmexp s).symm
    have he : (∑ i, (a' i t * m₀ i t + a i t * (R₀ i t - H₀ i t))) =
        q t + R t - H t := by
      simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← hqexp t, ← hRexp t ht', ← hHexp t]
      ring
    simpa only [Pi.mul_apply, hf, he] using hs
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) T))
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable f volume u v :=
    (hf.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have he_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T)
      (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) (huv : u ≤ v) :
      m v - m u = ∫ t in u..v, q t + R t - H t := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hm.mono (Icc_subset_Icc hu.1 hv.2)) _ (hi _ ((hq.add hR).sub hH) u hu v hv)
    intro t ht
    have ht0 : (0 : ℝ) < t := hu.1.trans_lt ht.1
    have htT : t < T := ht.2.trans_le hv.2
    exact (hd t ⟨ht0.le, htT⟩).hasDerivAt (Icc_mem_nhds ht0 htT)
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T)
      (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) :
      m v - m u = ∫ t in u..v, q t + R t - H t := by
    rcases le_total u v with huv | hvu
    · exact he_le u hu v hv huv
    · rw [intervalIntegral.integral_symm, ← he_le v hv u hu hvu]
      ring
  refine ⟨?_, hm, hq, hH, hR, hd, ?_, ?_⟩
  · intro t ht
    exact ⟨((hw (β t)).1 t ht).1, ((hw (β' t)).1 t ht).1,
      ((hw (β t)).1 t ht).2.1, hdR t ht (β t)⟩
  · intro u hu v hv
    exact ⟨hi q hq u hu v hv, hi H hH u hu v hv, hi R hR u hu v hv, he u hu v hv⟩
  · intro h0 hT0
    have hz0 : m 0 = 0 := by dsimp only [m]; rw [h0, map_zero]
    have hzT : m T = 0 := by dsimp only [m]; rw [hT0, map_zero]
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
    have h := he 0 h0mem T hTmem
    have hiq := hi q hq 0 h0mem T hTmem
    have hiH := hi H hH 0 h0mem T hTmem
    have hiR := hi R hR 0 h0mem T hTmem
    rw [hz0, hzT, sub_self, intervalIntegral.integral_sub (hiq.add hiR) hiH,
      intervalIntegral.integral_add hiq hiR] at h
    rw [intervalIntegral.integral_sub hiH hiR]
    linarith

/-- Canonical finite evolution has the variable-test identity, its actual projected
initial value, and exact agreement with the named evolution operator. -/
theorem vectorGalerkinPath_variable_test_identity
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (u : TensorL2 1 0 (S.family.metric c)) :
    let γ := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
    VectorGalerkinVariableTestStatement S J hJ c T γ ∧
    γ 0 = vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u ∧
    ∀ t : Icc (0 : ℝ) T,
      vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar t u = γ t := by
  exact ⟨(vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u).variable_test_identity
    hS hT hreg, vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u,
    fun t => vectorGalerkinEvolution_apply S J hJ hS hJi hT hreg hscalar t u⟩

end DifferentialGeometry.PDE.RicciFlow
