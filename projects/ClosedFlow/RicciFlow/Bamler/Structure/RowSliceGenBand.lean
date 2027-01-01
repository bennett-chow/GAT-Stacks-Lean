/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenStatements
import RicciFlow.Bamler.Structure.AlmostRadialConstruction
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Cutoff.SmoothStepMass

/-! # Row facts on the age band with `k` coordinates (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032) and its proof (lines 4034–4130).

Band facts for `k`-split static rows on the age band `[T - 2, T - 1]`: smoothness of the
metric, the coordinates and the almost-radial potential, probability of the slices,
integrability of continuous row integrands, joint continuity of the dimension-`n` defect
integrands of `RowSliceGenStatements`, the clauses `Hq`, `Eq` at `α = 0`, and the Gram bound.
These are the `k`-coordinate versions of the band facts of the `n = 4` proof files, restated
here so that the dimension-`n` tail imports no `n = 4` proof module.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The age band `[T - 2, T - 1]` lies in every unit band `[T - e⁻¹, T - e]`, `e ≤ 1/2`. -/
theorem ageBand_integral_leGn {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2)
    (hF0 : ∀ t, 0 ≤ F t)
    (hi : IntegrableOn F (uIcc (splittingStart T e 1) (splittingEnd T e 1))) :
    ∫ t in Icc (T - 2) (T - 1), F t ≤
      ∫ t in (splittingStart T e 1)..(splittingEnd T e 1), F t := by
  have h2 : (2 : ℝ) ≤ e⁻¹ := by
    have := one_div_le_one_div_of_le he0 he
    simpa using this
  have hs : splittingStart T e 1 ≤ T - 2 := by
    simp only [splittingStart, one_pow, mul_one]; linarith
  have hd : T - 1 ≤ splittingEnd T e 1 := by
    simp only [splittingEnd, one_pow, mul_one]; linarith
  have hsd : splittingStart T e 1 ≤ splittingEnd T e 1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [uIcc_of_le hsd] at hi
  exact intervalIntegral.integral_mono_interval hs (by linarith) hd
    (Eventually.of_forall hF0) ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hi)

/-- `ageBand_integral_leGn` with integrability on the closed band. -/
theorem ageBand_integral_le_of_IccGn {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2)
    (hF0 : ∀ t, 0 ≤ F t)
    (hi : IntegrableOn F (Icc (splittingStart T e 1) (splittingEnd T e 1))) :
    ∫ t in Icc (T - 2) (T - 1), F t ≤
      ∫ t in (splittingStart T e 1)..(splittingEnd T e 1), F t := by
  have h2 : (2 : ℝ) ≤ e⁻¹ := by
    have := one_div_le_one_div_of_le he0 he
    simpa using this
  have hsd : splittingStart T e 1 ≤ splittingEnd T e 1 := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]; linarith
  exact ageBand_integral_leGn he0 he hF0 (by rwa [uIcc_of_le hsd])

omit [FiniteDimensional ℝ E] in
/-- A slice of a jointly smooth function on `U ×ˢ univ` is smooth. -/
theorem contMDiff_slice_of_contMDiffOnGn {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {F : ℝ → M → ℝ} {U : Set ℝ}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F t) :=
  h.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ => ⟨ht, mem_univ _⟩

/-! ## Row facts on the age band -/

section Band
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.ageBand_subset_splitGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    Icc ((X i).time - 2) ((X i).time - 1) ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ hδ4
    simpa using this
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem SplitStaticRows.ageBand_subset_kernelGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    Icc ((X i).time - 2) ((X i).time - 1) ⊆ Ico (X i).kernelStart (X i).time := by
  intro t ht
  have h1 := (hrows.ageBand_subset_splitGn i ht).1
  exact ⟨(hrows.kernel_start i).trans h1, by linarith [ht.2]⟩

theorem SplitStaticRows.locallySmoothGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart (X i).time :=
  (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular i)

theorem SplitStaticRows.kernelStart_lt_timeGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    (X i).kernelStart < (X i).time := by
  have h := hrows.ageBand_subset_kernelGn i
    (show (X i).time - 2 ∈ Icc ((X i).time - 2) ((X i).time - 1) from ⟨le_rfl, by linarith⟩)
  exact h.1.trans_lt h.2

theorem SplitStaticRows.ageBand_metricGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (X i).data.M =>
        (⟨p.2, ((X i).data.S.base.metric p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : (X i).data.M =>
            TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (hrows.locallySmoothGn i).contMDiffOn.mono (prod_mono
    (fun _ ht => ⟨(hrows.ageBand_subset_kernelGn i ht).1,
      (hrows.ageBand_subset_kernelGn i ht).2.le⟩) subset_rfl)

theorem SplitStaticRows.ageBand_coordGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.split i).smooth j).mono (prod_mono (hrows.ageBand_subset_splitGn i) subset_rfl)

theorem SplitStaticRows.ageBand_potentialGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.ageBand_subset_kernelGn i)
    (fun j => hrows.ageBand_coordGn i j) 1 _

theorem SplitStaticRows.ageBand_kernelPotentialGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => kernelPotential (X i).data.S.base.metric (X i).kernel t
        (X i).time (X i).data.basepoint x))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (kernelPotential_contMDiffOn_earlier (X i).isKernel le_rfl (X i).data.basepoint).mono
    (prod_mono (hrows.ageBand_subset_kernelGn i) subset_rfl)

theorem SplitStaticRows.ageBand_probGn (hrows : SplitStaticRows k A X δ y) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) :
    IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint t) :=
  (X i).isKernel.isProbabilityMeasure_conjugate (hrows.ageBand_subset_kernelGn i ht).1
    (hrows.ageBand_subset_kernelGn i ht).2.le le_rfl _

theorem SplitStaticRows.ageBand_slice_integrableGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc ((X i).time - 2) ((X i).time - 1)) :
    Integrable (F t) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint t) := by
  have := hrows.ageBand_probGn i ht
  exact (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem SplitStaticRows.ageBand_continuousOnGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, F t x ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint t) (Icc ((X i).time - 2) ((X i).time - 1)) :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmoothGn i)
    (hrows.kernelStart_lt_timeGn i) le_rfl _
    (fun _ ht => ⟨(hrows.ageBand_subset_kernelGn i ht).1,
      (hrows.ageBand_subset_kernelGn i ht).2.le⟩)
    F hF

theorem SplitStaticRows.ageBand_integrableOnGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    IntegrableOn (fun t => ∫ x, F t x ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint t) (Icc ((X i).time - 2) ((X i).time - 1)) :=
  (hrows.ageBand_continuousOnGn i F hF).integrableOn_Icc

/-- Band integrals of row integrands are additive. -/
theorem SplitStaticRows.ageBand_integral_addGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (F G : ℝ → (X i).data.M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, (F t x + G t x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) =
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, F t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) +
      ∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, G t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t := by
  rw [← integral_add (hrows.ageBand_integrableOnGn i F hF)
    (hrows.ageBand_integrableOnGn i G hG)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    integral_add (hrows.ageBand_slice_integrableGn i F hF ht)
      (hrows.ageBand_slice_integrableGn i G hG ht)

/-- Band integrals of finite sums of row integrands are sums of band integrals. -/
theorem SplitStaticRows.ageBand_integral_sumGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    {ι : Type*} (s : Finset ι) (F : ι → ℝ → (X i).data.M → ℝ)
    (hF : ∀ j, ContinuousOn (Function.uncurry (F j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ)) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, ∑ j ∈ s, F j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) =
      ∑ j ∈ s, ∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, F j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t := by
  rw [← integral_finsetSum _ fun j _ => hrows.ageBand_integrableOnGn i _ (hF j)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    integral_finsetSum _ fun j _ => hrows.ageBand_slice_integrableGn i _ (hF j) ht

end Band

/-! ## Continuity of the row integrands with `k` coordinates -/

section Continuity
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_hessDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHessDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_hessian_error_sq_continuousOn (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmoothGn i)
    (hrows.ageBand_subset_kernelGn i ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) le_rfl
    (fun t ht => (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.ageBand_subset_kernelGn i ht).1, (hrows.ageBand_subset_kernelGn i ht).2.le⟩))
    (fun j => hrows.ageBand_coordGn i j) 1 _

theorem SplitStaticRows.continuousOn_gramEntryGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (j : Fin k) :
    ContinuousOn (Function.uncurry (rowBandGramEntryGen (X i) (y i) j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metricGn i) (y i j)
    (hrows.ageBand_coordGn i j)).sub continuousOn_const).abs

theorem SplitStaticRows.continuousOn_gramDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGramDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin k, rowBandGramEntryGen (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.continuousOn_gramEntryGn i j

theorem SplitStaticRows.continuousOn_energyDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandEnergyDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metricGn i) _
    (hrows.ageBand_potentialGn i)).sub
    (continuousOn_const.mul (hrows.ageBand_potentialGn i).continuousOn)).abs

theorem SplitStaticRows.continuousOn_pairingDefectGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M => ∑ j : Fin k, |y i j z.1 z.2| *
    |((X i).data.S.base.metric z.1).inner z.2
      (gradientFun ((X i).data.S.base.metric z.1)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) z.1) z.2)
      (gradientFun ((X i).data.S.base.metric z.1) (y i j z.1) z.2)|) _
  exact continuousOn_finsetSum _ fun j _ =>
    (hrows.ageBand_coordGn i j).continuousOn.abs.mul
      (gradient_pairing_continuousOn_family _ (hrows.ageBand_metricGn i) _ (y i j)
        (hrows.ageBand_potentialGn i) (hrows.ageBand_coordGn i j)).abs

theorem SplitStaticRows.continuousOn_driftIntegrandGn_abs (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (m : ℝ) :
    ContinuousOn (fun z : ℝ × (X i).data.M => |rowBandDriftIntegrandGen (X i) (y i) m z.1 z.2|)
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hq := hrows.ageBand_potentialGn i
  have hm := hrows.ageBand_metricGn i
  have hL := (contMDiffOn_laplacian_of_joint_metric_within_normed _ hm hq).continuousOn
  have hP := gradient_pairing_continuousOn_family _ hm _ _
    (hrows.ageBand_kernelPotentialGn i) hq
  have hD : ContinuousOn (fun z : ℝ × (X i).data.M =>
      almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) z.1 z.2 / ((X i).time - z.1))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
    hq.continuousOn.div (continuousOn_const.sub continuousOn_fst) fun z hz => by
      have := hz.1.2
      linarith
  exact (((hL.sub hP).sub continuousOn_const).add hD).abs

end Continuity

/-! ## The radial clauses and the Gram bound on the age band -/

section Clauses
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- Clauses `Hq` and `Eq` at `α = 0`, `r = 1`, `Y = A`, on the age band. -/
theorem SplitStaticRows.ageBand_radial_clausesGn [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandHessDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e ∧
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        ∫ x, rowBandEnergyDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e := by
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, -, hEi, -, hHb, -, hEb, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hEi hEb
  exact ⟨(ageBand_integral_leGn he0 he
      (fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) hHi).trans hHb,
    (ageBand_integral_leGn he0 he (fun t => integral_nonneg fun x => abs_nonneg _) hEi).trans
      hEb⟩

/-- The strong splitting Gram bound for one diagonal entry, on the age band. -/
theorem SplitStaticRows.ageBand_gram_leGn (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ δ i := by
  have hc := hrows.continuousOn_gramEntryGn i j
  have hint := hrows.ageBand_integrableOnGn i _ hc
  have hgram := (hrows.split i).gram j j
  have key : ENNReal.ofReal (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ ENNReal.ofReal (δ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)]
    refine le_trans ?_ hgram
    unfold splittingGramError
    simp only [↓reduceIte, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ t in Icc ((X i).time - 2) ((X i).time - 1), ∫⁻ x,
          ENNReal.ofReal (rowBandGramEntryGen (X i) (y i) j t x)
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            ofReal_integral_eq_lintegral_ofReal (hrows.ageBand_slice_integrableGn i _ hc ht)
              (Eventually.of_forall fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono_set (hrows.ageBand_subset_splitGn i)
  exact (ENNReal.ofReal_le_ofReal_iff (hrows.tolerance_pos i).le).mp key

/-- The Gram defect on the age band is at most `k δᵢ`. -/
theorem SplitStaticRows.ageBand_gramDefect_leGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ k * δ i := by
  have h := hrows.ageBand_integral_sumGn i Finset.univ
    (fun j t x => rowBandGramEntryGen (X i) (y i) j t x) (hrows.continuousOn_gramEntryGn i)
  unfold rowBandGramDefectGen
  rw [h]
  calc _ ≤ ∑ _j : Fin k, δ i := Finset.sum_le_sum fun j _ => hrows.ageBand_gram_leGn i j
    _ = k * δ i := by simp

end Clauses

end RicciFlow.Bamler.Structure
