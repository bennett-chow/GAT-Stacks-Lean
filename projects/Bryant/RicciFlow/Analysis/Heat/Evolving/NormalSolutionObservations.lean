/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataInitial
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionUniqueness
import RicciFlow.Analysis.Manifold.ChartJetTimeRegularity

/-!
# Every finite observation order for the actual continuous-data solution

One fixed classical construction has continuous higher spatial observations
and one genuine time derivative in the corresponding lower observations at
positive times. The input is only continuous; its derivatives are never used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual continuous-data solution is continuous in Cm+2 and C1 in Cm on its
positive-gap time slab, including its terminal endpoint in the within-set sense. -/
theorem NormalParametrixAtlas.continuousDataSolution_chart_classical
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : ((m + 2 : ℕ) : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ) :
    ∃ hK : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (d.continuousDataSolution b q₀ g Q N a z s t φ),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Ioc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hK) (Ioc s z) ∧
      ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Ioc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ)
        (fun t ht => (hK t ht).of_le (by simp))) (Ioc s z) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg (m + 2)) hN
  have hN1 : 1 ≤ N := by
    have hp : (0 : ℝ) < (N : ℝ) := hN₀.trans_le (sub_le_self _ (by positivity))
    have : 0 < N := by exact_mod_cast hp
    omega
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, hA, hcA⟩ := d.correctionAction_regular b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs φ hφ
  let f := fun r => d.correctionAction b q₀ g Q N a z s r φ
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r) :=
    fun r hr => hA r (hsub hr)
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property)) :=
    hcA.comp (continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property))
  obtain ⟨hV, hcV, _, _, hC1V, _⟩ := d.heatPotential_C1_duhamel b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN1 hsz (hsub.trans hKJ) f hf hc
  let P : ℝ → M → ℝ := fun t =>
    normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
  let W : ℝ → M → ℝ := fun t => d.heatPotential b g Q N s t f
  have hTU : Ioc s z ⊆ J ∩ Ioi s := fun t ht => ⟨hKJ (hsub ⟨ht.1.le, ht.2⟩), ht.1⟩
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (Function.uncurry P) ((J ∩ Ioi s) ×ˢ univ) :=
    (d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ).of_le (by simp)
  have hP (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (P t) :=
    contMDiff_parameter_slice (V := ℝ) (f := P) (m := m + 2) hj (hTU ht)
  have he (t : ℝ) (ht : t ∈ Ioc s z) :
      d.continuousDataSolution b q₀ g Q N a z s t φ = P t + W t := by
    funext x
    simp only [NormalParametrixAtlas.continuousDataSolution, extendedAction,
      ite_eq_right ht.1.ne, P, W, f, Pi.add_apply]
  let hK := fun t ht => ((hP t ht).add (hV t (Ioc_subset_Icc_self ht))).congr
    (fun x => congrFun (he t ht) x)
  refine ⟨hK, ?_, ?_⟩
  · have hcP := continuousOn_finiteChartJetFamily_of_contMDiff d.cores (m + 2) (Ioc s z)
      P hP (hj.mono (prod_mono hTU Subset.rfl))
    apply (hcP.add (hcV.mono Ioc_subset_Icc_self)).congr
    intro t ht
    simp only [Pi.add_apply]
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) _ hK ht (hK t ht),
      finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) P hP ht (hP t ht),
      finiteChartJetFamily_eq d.cores (m + 2) (Icc s z) _ hV (Ioc_subset_Icc_self ht)
        (hV t (Ioc_subset_Icc_self ht))]
    exact (finiteChartJetObservation_congr d.cores (m + 2) (hK t ht)
      ((hP t ht).add (hV t (Ioc_subset_Icc_self ht))) (he t ht)).trans
      (finiteChartJetObservation_add d.cores (m + 2) (P t) (W t)
        (hP t ht) (hV t (Ioc_subset_Icc_self ht)))
  · have hj1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
        (Function.uncurry P) ((J ∩ Ioi s) ×ˢ univ) :=
      hj.of_le (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
    have hC1P := contDiffOn_one_finiteChartJetCurve d.cores m (hJ.inter isOpen_Ioi) P hj1
    apply ((hC1P.mono hTU).add (hC1V.mono Ioc_subset_Icc_self)).congr
    intro t ht
    rw [finiteChartJetFamily_eq d.cores m (Ioc s z) _ _ ht ((hK t ht).of_le (by simp)),
      finiteChartJetCurve_eq d.cores m (J ∩ Ioi s) P _ (hTU ht) ((hP t ht).of_le (by simp)),
      finiteChartJetFamily_eq d.cores m (Icc s z) _ _ (Ioc_subset_Icc_self ht)
        ((hV t (Ioc_subset_Icc_self ht)).of_le (by simp))]
    exact (finiteChartJetObservation_congr d.cores m ((hK t ht).of_le (by simp))
      (((hP t ht).add (hV t (Ioc_subset_Icc_self ht))).of_le (by simp)) (he t ht)).trans
      (finiteChartJetObservation_add d.cores m (P t) (W t)
        ((hP t ht).of_le (by simp)) ((hV t (Ioc_subset_Icc_self ht)).of_le (by simp)))

/-- One fixed original continuous-data solution is continuous in every finite
Cm+2 observation space and C1 in the corresponding Cm space on its positive-gap
time interval. Its original truncation order and values remain fixed. -/
theorem NormalParametrixAtlas.continuousDataSolution_chart_classical_all_orders
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ) :
    ∃ hK : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (fun x => d.continuousDataSolution b q₀ g Q N a z s t φ x),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Ioc s z)
        (fun t x => d.continuousDataSolution b q₀ g Q N a z s t φ x) hK) (Ioc s z) ∧
      ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Ioc s z)
        (fun t x => d.continuousDataSolution b q₀ g Q N a z s t φ x)
        (fun t ht => (hK t ht).of_le (by simp))) (Ioc s z) := by
  let N' := m + Module.finrank ℝ E + 4
  have hN' : ((m + 2 : ℕ) : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    push_cast at hN'
    linarith
  obtain ⟨hK', hc, hd⟩ := d.continuousDataSolution_chart_classical b q₀ g hJ₀ hJ hg Q hQ hN'
    hKJ hJJ₀ hs hsz φ hφ
  have he (t : ℝ) (ht : t ∈ Ioc s z) (x : M) :
      d.continuousDataSolution b q₀ g Q N a z s t φ x =
      d.continuousDataSolution b q₀ g Q N' a z s t φ x :=
    d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg Q hQ hN₂' hKJ hJJ₀ hs hsz φ hφ
      (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ)
      (d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
        hs hsz φ hφ) t ⟨ht.1.le, ht.2⟩ x
  have hK (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (fun x => d.continuousDataSolution b q₀ g Q N a z s t φ x) :=
    (hK' t ht).congr (he t ht)
  have hobs (k : ℕ)
      (h₁ : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.continuousDataSolution b q₀ g Q N a z s t φ x))
      (h₂ : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.continuousDataSolution b q₀ g Q N' a z s t φ x)) :
      finiteChartJetFamily d.cores k (Ioc s z)
          (fun t x => d.continuousDataSolution b q₀ g Q N a z s t φ x) h₁ =
        finiteChartJetFamily d.cores k (Ioc s z)
          (fun t x => d.continuousDataSolution b q₀ g Q N' a z s t φ x) h₂ := by
    funext t
    by_cases ht : t ∈ Ioc s z
    · rw [finiteChartJetFamily_eq d.cores k (Ioc s z) _ h₁ ht (h₁ t ht),
        finiteChartJetFamily_eq d.cores k (Ioc s z) _ h₂ ht (h₂ t ht)]
      exact finiteChartJetObservation_congr d.cores k (h₁ t ht) (h₂ t ht) (funext (he t ht))
    · simp only [finiteChartJetFamily, dite_eq_right ht]
  refine ⟨hK, ?_, ?_⟩
  · rw [hobs (m + 2) hK hK']
    exact hc
  · rw [hobs m (fun t ht => (hK t ht).of_le (by simp))
      (fun t ht => (hK' t ht).of_le (by simp))]
    exact hd

end HeatParametrix
