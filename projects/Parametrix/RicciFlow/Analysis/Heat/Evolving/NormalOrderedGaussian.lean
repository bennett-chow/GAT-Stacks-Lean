/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOrderedConvolution
import RicciFlow.Analysis.Heat.GaussianOrderedTime

/-!
# Actual geometric Volterra terms satisfy exact Gaussian majorants

The original finite parametrix is reordered into later-endpoint-first form
and zero-truncated only outside the closed carrier and positive-gap domain.
The diagonal singularity does not require a pointwise bound on the seed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- One set of geometric constants controls every actual seeded Volterra
term, with the exact factorial, residual time power and single width loss. -/
theorem NormalParametrixAtlas.seededResidualTerm_gaussian_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ B ≥ 1, ∃ c > 0, ∃ A ≥ 1, ∀ n : ℕ, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → ∀ x y : M,
      ‖d.seededResidualTerm b q g N a z n (t, x) (s, y)‖ ≤
        B ^ (n + 2) * A ^ (n + 1) * (n + 2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (t - s) ^ ((n + 1) * (N + 1)) / ((n + 1).factorial : ℝ) *
            riemannianGaussian q (2 * c) (t - s) x y := by
  have hloc : LocallySmoothOn g (Icc a z) := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), mem_univ _⟩, fun z => (g z.1).inner z.2,
      hg, fun _ _ _ => rfl⟩
  obtain ⟨B, hB, c, hc, hbounds⟩ := d.reference_gaussian_bounds b g N haz.le hKJ hloc q
  obtain ⟨A, hA, hmass⟩ := hloc.exists_uniform_gaussian_mass_bound isCompact_Icc q
    (show 0 < 2 * c by positivity) (sub_pos.mpr haz)
  refine ⟨B, hB, c, hc, A, hA, fun n s t has hst htz x y => ?_⟩
  let : PseudoMetricSpace M := q.toPseudoMetricSpace
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have hGaussian (cc hh : ℝ) (u w : M) :
      metricGaussian ((Module.finrank ℝ E : ℝ) / 2) cc hh u w =
        riemannianGaussian q cc hh u w := rfl
  let P := normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z
  let R := normalResidualKernelOnSlab g (fun _ _ => 0) d.coefficients d.domain d.radius N a z
  let F := Function.update (fun _ : ℕ => R) 0 P
  have hs : s ∈ Icc a z := ⟨has, hst.le.trans htz⟩
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  obtain ⟨_, htime, he⟩ := d.seededResidualTerm_eq_ordered b q g hJ₀ hJ hg hN hKJ hJJ₀ n hs ht x y
  let m := n + 1
  let μ : (Fin m → ℝ) → ℕ → Measure M := fun v i =>
    riemannianVolumeMeasure (I := I) (M := M)
      (g (if hi : i - 1 < m then v ⟨i - 1, hi⟩ else a))
  have hμ (v : Fin m → ℝ) (i : Fin m) : μ v (i.val + 1) =
      riemannianVolumeMeasure (I := I) (M := M) (g (v i)) := by simp [μ]
  let : ∀ v i, IsFiniteMeasure (μ v i) := fun _ _ =>
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hmP := d.seedKernelOnSlab_measurable b g (fun _ _ => 0) N hKJ
  have hmR := (d.residualKernelOnSlab_measurable_bound b g hJ₀ hJ hg
    (fun _ _ => 0) contMDiffOn_const hN hKJ).1
  have hmF (i : ℕ) : Measurable (Function.uncurry (F i)) := by
    by_cases hi : i = 0
    · subst i
      exact hmP
    · simpa only [F, Function.update_of_ne hi] using hmR
  have hf (v : Fin m → ℝ) (_hv : v ∈ orderedTimeSimplex m s t) (i : ℕ) (_hi : i ≤ m) :
      Measurable (Function.uncurry (spacetimeChainFactor F m s t v i)) := by
    unfold spacetimeChainFactor
    split_ifs
    · exact (hmF i).comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    · exact measurable_const
  have hb (v : Fin m → ℝ) (hv : v ∈ orderedTimeSimplex m s t) (i : ℕ) (hi : i ≤ m)
      (u w : M) : ‖spacetimeChainFactor F m s t v i u w‖ ≤
      seededResidualCoefficient N B (orderedTimeGapAt m s t v) i *
        metricGaussian ((Module.finrank ℝ E : ℝ) / 2) c (orderedTimeGapAt m s t v i) u w := by
    let times : Fin (m + 2) → ℝ := Fin.cons t (Fin.snoc v s)
    let j : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hmem (k : Fin (m + 2)) : times k ∈ Icc a z := by
      refine Fin.cases ?_ (fun k => ?_) k
      · exact ht
      · simp only [times, Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simpa only [Fin.snoc_last] using hs
        · simpa only [Fin.snoc_castSucc] using
            orderedTimeSimplex_subset_cube m has htz hv k (mem_univ _)
    have hgap : times j.succ < times j.castSucc := hv j
    have hgapeq : orderedTimeGapAt m s t v i = times j.castSucc - times j.succ := by
      exact orderedTimeGapAt_fin m s t v j
    have hbase := hbounds (times j.succ) (times j.castSucc) (hmem j.succ).1
      hgap (hmem j.castSucc).2 u w
    have hseed : ‖P (times j.castSucc, u) (times j.succ, w)‖ ≤
        B * metricGaussian ((Module.finrank ℝ E : ℝ) / 2) c
          (times j.castSucc - times j.succ) u w := by
      rw [show P = normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z from rfl,
        normalSeedKernelOnSlab_eq g d.coefficients d.domain d.radius N _ _
          (hmem j.castSucc) (hmem j.succ) hgap, Real.norm_eq_abs]
      simpa only [hGaussian, riemannianGaussian, riemannianEDistOf_comm] using hbase.1
    have hres : ‖R (times j.castSucc, u) (times j.succ, w)‖ ≤
        B * (times j.castSucc - times j.succ) ^ N *
          metricGaussian ((Module.finrank ℝ E : ℝ) / 2) c
            (times j.castSucc - times j.succ) u w := by
      rw [show R = normalResidualKernelOnSlab g (fun _ _ => 0)
          d.coefficients d.domain d.radius N a z from rfl,
        normalResidualKernelOnSlab_eq g (fun _ _ => 0) d.coefficients d.domain d.radius N _ _
          (hmem j.castSucc) (hmem j.succ)]
      simp only [normalResidualKernel, normalCausalResidual, ite_eq_left hgap, Real.norm_eq_abs]
      simpa only [hGaussian, riemannianGaussian, riemannianEDistOf_comm] using hbase.2
    simp only [spacetimeChainFactor, dite_eq_left (Nat.lt_succ_of_le hi)]
    change ‖F i (times j.castSucc, u) (times j.succ, w)‖ ≤ _
    rw [hgapeq]
    by_cases hi0 : i = 0
    · subst i
      simpa only [F, Function.update_self, seededResidualCoefficient, ite_true] using hseed
    · simpa only [F, Function.update_of_ne hi0, seededResidualCoefficient,
        ite_eq_right hi0, hgapeq] using hres
  have htime' : AEStronglyMeasurable
      (fun v => ∫ w : Fin m → M, realKernelChainProduct (spacetimeChainFactor F m s t v) m x y w
        ∂Measure.pi (fun i : Fin m => μ v (i.val + 1)))
      ((Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict
        (orderedTimeSimplex m s t)) := by
    simpa only [hμ] using htime.aestronglyMeasurable
  have hgapT (v : Fin m → ℝ) (hv : v ∈ orderedTimeSimplex m s t) (i : ℕ) (hi : i ≤ m) :
      0 < orderedTimeGapAt m s t v i ∧ orderedTimeGapAt m s t v i ≤ z - a := by
    have he := orderedTimeGapAt_fin m s t v (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1))
    rw [he]
    exact ⟨orderedTimeGap_pos m s t v hv _,
      (orderedTimeGap_le m s t v hv _).trans (sub_le_sub htz has)⟩
  have hrow (v : Fin m → ℝ) (hv : v ∈ orderedTimeSimplex m s t) (i : ℕ) (hi : i < m) (u : M) :
      (∫⁻ w, ENNReal.ofReal (metricGaussian ((Module.finrank ℝ E : ℝ) / 2)
        (2 * c) (orderedTimeGapAt m s t v i) u w) ∂μ v (i + 1)) ≤ ENNReal.ofReal A := by
    have hvi := orderedTimeSimplex_subset_cube m has htz hv ⟨i, hi⟩ (mem_univ _)
    simpa only [μ, Nat.add_sub_cancel, dite_eq_left hi, hGaussian] using
      (hmass _ hvi _ (hgapT v hv i hi.le).1 (hgapT v hv i hi.le).2 u).1
  have hcol (v : Fin m → ℝ) (hv : v ∈ orderedTimeSimplex m s t)
      (i : ℕ) (hi0 : 0 < i) (hi : i ≤ m) (w : M) :
      (∫⁻ u, ENNReal.ofReal (metricGaussian ((Module.finrank ℝ E : ℝ) / 2)
        (2 * c) (orderedTimeGapAt m s t v i) u w) ∂μ v i) ≤ ENNReal.ofReal A := by
    have hidx : i - 1 < m := by omega
    have hvi := orderedTimeSimplex_subset_cube m has htz hv ⟨i - 1, hidx⟩ (mem_univ _)
    simpa only [μ, dite_eq_left hidx, hGaussian] using
      (hmass _ hvi _ (hgapT v hv i hi).1 (hgapT v hv i hi).2 w).2
  have hh := (integrable_orderedGaussianChain_and_norm_integral_le m N hst μ
    (spacetimeChainFactor F m s t) hf (by positivity) hc (zero_le_one.trans hA)
    (zero_le_one.trans hB) hb hrow hcol x y htime').2.2
  rw [he]
  simpa only [hμ, m, Nat.add_assoc, Nat.reduceAdd, hGaussian, Nat.cast_add, Nat.cast_one,
    add_assoc, one_add_one_eq_two] using hh

end HeatParametrix
