/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Manifold.ChartJetTimeRegularity

/-!
# Classical time regularity of the actual corrected kernel

The original corrected kernel is continuous in the higher finite spatial norm
and genuinely C1 in the lower finite spatial norm throughout its positive-gap
half-open time slab. The initial density value is not used.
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

/-- The actual corrected kernel is continuous in Cm+2 and C1 in Cm on its
positive-gap time slab, including its terminal endpoint in the within-set sense. -/
theorem NormalParametrixAtlas.correctedKernel_chart_classical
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (y : M) :
    ∃ hK : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x)),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Ioc s z)
        (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) hK) (Ioc s z) ∧
      ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Ioc s z)
        (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x))
        (fun t ht => (hK t ht).of_le (by simp))) (Ioc s z) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg (m + 2)) hN
  have hN1 : 1 ≤ N := by
    have hp : (0 : ℝ) < (N : ℝ) := hN₀.trans_le (sub_le_self _ (by positivity))
    have : 0 < N := by exact_mod_cast hp
    omega
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations
    b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
  let f : ℝ → M → ℝ := fun r v =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, v) (s, y)
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r) :=
    fun r hr => hF (⟨r, hsub hr⟩, (⟨s, hs⟩, y))
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property)) :=
    hcF.comp ((continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property)).prodMk
      (continuous_const (y := ((⟨s, hs⟩ : Icc a z), y))))
  obtain ⟨hV, hcV, _, _, hC1V, _⟩ := d.heatPotential_C1_duhamel b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN1 hsz (hsub.trans hKJ) f hf hc
  let P : ℝ → M → ℝ := fun t x =>
    normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)
  let W : ℝ → M → ℝ := fun t => d.heatPotential b g Q N s t f
  have hTU : Ioc s z ⊆ J ∩ Ioi s := fun t ht => ⟨hKJ (hsub ⟨ht.1.le, ht.2⟩), ht.1⟩
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (Function.uncurry P) ((J ∩ Ioi s) ×ˢ univ) :=
    (d.contMDiffOn_parametrix_fixed_pole b g Q N s y).of_le (by simp)
  have hP (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (P t) :=
    contMDiff_parameter_slice (V := ℝ) (f := P) (m := m + 2) hj (hTU ht)
  let hK := fun t ht => (hP t ht).add (hV t (Ioc_subset_Icc_self ht))
  refine ⟨hK, ?_, ?_⟩
  · have hcP := continuousOn_finiteChartJetFamily_of_contMDiff d.cores (m + 2) (Ioc s z)
      P hP (hj.mono (prod_mono hTU Subset.rfl))
    apply (hcP.add (hcV.mono Ioc_subset_Icc_self)).congr
    intro t ht
    change finiteChartJetFamily d.cores (m + 2) (Ioc s z) (fun r => P r + W r) hK t =
      finiteChartJetFamily d.cores (m + 2) (Ioc s z) P hP t +
        finiteChartJetFamily d.cores (m + 2) (Icc s z) W hV t
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) _ hK ht (hK t ht),
      finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) P hP ht (hP t ht),
      finiteChartJetFamily_eq d.cores (m + 2) (Icc s z) _ hV (Ioc_subset_Icc_self ht)
        (hV t (Ioc_subset_Icc_self ht))]
    exact finiteChartJetObservation_add d.cores (m + 2) (P t) (W t)
      (hP t ht) (hV t (Ioc_subset_Icc_self ht))
  · have hj1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
        (Function.uncurry P) ((J ∩ Ioi s) ×ˢ univ) :=
      hj.of_le (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
    have hC1P := contDiffOn_one_finiteChartJetCurve d.cores m (hJ.inter isOpen_Ioi) P hj1
    apply ((hC1P.mono hTU).add (hC1V.mono Ioc_subset_Icc_self)).congr
    intro t ht
    change finiteChartJetFamily d.cores m (Ioc s z) (fun r => P r + W r)
      (fun r hr => (hK r hr).of_le (by simp)) t =
      finiteChartJetCurve d.cores m (J ∩ Ioi s) P (hj1.of_le (by simp)) t +
        finiteChartJetFamily d.cores m (Icc s z) W
          (fun r hr => (hV r hr).of_le (by simp)) t
    rw [finiteChartJetFamily_eq d.cores m (Ioc s z) _ _ ht ((hK t ht).of_le (by simp)),
      finiteChartJetCurve_eq d.cores m (J ∩ Ioi s) P _ (hTU ht) ((hP t ht).of_le (by simp)),
      finiteChartJetFamily_eq d.cores m (Icc s z) _ _ (Ioc_subset_Icc_self ht)
        ((hV t (Ioc_subset_Icc_self ht)).of_le (by simp))]
    exact finiteChartJetObservation_add d.cores m (P t) (W t)
      ((hP t ht).of_le (by simp)) ((hV t (Ioc_subset_Icc_self ht)).of_le (by simp))

end HeatParametrix
