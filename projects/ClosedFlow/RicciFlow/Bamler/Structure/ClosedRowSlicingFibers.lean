/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibers
import RicciFlow.Analysis.Calculus.Inverse.TransverseSquare
import RicciFlow.Bamler.Structure.UnitSlicingEnergyBudget
import DifferentialGeometry.Analysis.Integration.Measure.ModelChange
import DifferentialGeometry.Geometry.Operator.ModelChange

/-! # Common regular fibers on actual closed unit source rows

The same manifolds, actual supplied kernels, original potentials and original
splitting coordinates are retained. A linear model change supplies the finite
Euclidean model required by scalar coarea; its actual volume is unchanged.
The source tests produce the macroscopic time-energy budget. Quantitative
transverse disks produce nonempty fibers in one fixed finite potential sublevel.

The quantitative small projected bad-image bounds remain explicit geometric
inputs. No joint fiber-energy measurability or chosen regular fiber is supplied.
Almost-selfsimilarity is an explicit source hypothesis in this specialization.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- One nonempty regular bounded-energy fiber on EVERY presented actual row,
with each fixed test eventually valid on this SAME sequence. The energy and
nonemptiness inputs of abstract coarea selection are derived here from the
literal source tests and quantitative transverse disks. The finite potential
cutoff witness and the test conclusion use the unchanged original source data. -/
theorem exists_common_actual_closed_row_regular_fibers
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (Ψ : ∀ i, ℝ → EuclideanSpace ℝ (Fin 2) → (X i).data.M) (F₀ : ℝ)
    (hΨdiff : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      DifferentiableAt ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z)
    (hΨderiv : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      ‖fderiv ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4)
    (hΨcenter : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) →
      ‖WithLp.toLp 2 (fun j => y i j t (Ψ i t 0))‖ ≤ 1 / 4)
    (hΨpotential : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint
        (Ψ i t z) ≤ F₀)
    (Good : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ))) (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i m t, t ∈ Ioo (-2 : ℝ) (-1) → ∀ x : (X i).data.M,
      y i 0 t x ∈ Ioo (-1 : ℝ) 1 → y i 1 t x ∈ Ioo (-1 : ℝ) 1 →
      ¬ Good i m t x → (t, (y i 0 t x, y i 1 t x)) ∈ B i m) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ m, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            Good i m (z i).time x := by
  classical
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa only [finrank_euclideanSpace_fin] using hdim)
  let I4 := (𝓘(ℝ, E)).transContinuousLinearEquiv e
  let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
  let f := fun i t => kernelPotential (X i).data.S.base.metric (X i).kernel t 0
    (X i).data.basepoint
  let w := fun i t x => ENNReal.ofReal
    (normGradSqFun ((X i).data.S.base.metric t) (f i t) x ^ 2 * Real.exp (-f i t x))
  let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
  let _ : ∀ i, TopologicalSpace (X i).data.M := fun i => (X i).data.topology
  let _ : ∀ i, ChartedSpace E (X i).data.M := fun i => (X i).data.charted
  let _ : ∀ i, IsManifold I4 ∞ (X i).data.M := fun _ => inferInstance
  let _ : ∀ i, T2Space (X i).data.M := fun i => (X i).data.t2
  let _ : ∀ i, CompactSpace (X i).data.M := fun i => (X i).compact
  have hinv (i : ℕ) : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (hst i).epsilon_pos]
    linarith only [hδ i]
  have ha4 (i : ℕ) : (X i).kernelStart ≤ -4 := by
    have hh := ha i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv i]
  have hband (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      t ∈ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv i, hδ i]
  have hcoord (i : ℕ) (j : Fin 2) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      ContMDiff I4 𝓘(ℝ, ℝ) ∞ (y i j t) :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr
      (splitting_component_contMDiff ((hy i).smooth j) (hband i t ht))
  have hw (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) : Measurable (w i t) := by
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i t) :=
      kernelPotential_contMDiff (X i).isKernel (by linarith only [ha4 i, ht.1])
        (by linarith only [ht.2]) (by simp only [htime i, le_refl]) (X i).data.basepoint
    exact (ENNReal.continuous_ofReal.comp
      (((normGradSqFun_continuous ((X i).data.S.base.metric t) hf).pow 2).mul
        (Real.continuous_exp.comp hf.continuous.neg))).measurable
  have hmacro (i : ℕ) :
      AEMeasurable (fun t => ∫⁻ x, w i t x
        ∂riemannianVolumeMeasure (I := I4) (M := (X i).data.M) (g4 i t))
          (volume.restrict (Ioo (-2 : ℝ) (-1))) ∧
      (∫⁻ t in Ioo (-2 : ℝ) (-1), ∫⁻ x, w i t x
        ∂riemannianVolumeMeasure (I := I4) (M := (X i).data.M) (g4 i t)) ≤ C := by
    have hh := (X i).slicing_potential_lintegral_measurable_and_le hdim
      (by linarith only [hδ i] : δ i ≤ 1 / 2)
      (by simpa only [htime i] using ha i) (by simpa only [htime i] using hJ i)
      (by simpa only [htime i] using hss i) (hst i)
    simpa only [g4, I4, w, f, C, sliceVolume, htime i, ENNReal.ofReal, zero_sub,
      riemannianVolumeMeasure_transContinuousLinearEquiv] using hh
  have hdisk (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1))
      (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1) :
      ∃ x : (X i).data.M, y i 0 t x = s ∧ y i 1 t x = a ∧ f i t x ≤ F₀ := by
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j => if j = 0 then s else a)
    have happ : ApproximatesLinearOn φ
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (Metric.closedBall 0 3) (1 / 4) :=
      RicciFlow.Analysis.approximates_id_on_closedBall_of_fderiv_sub_le
      (c := (1 / 4 : ℝ≥0)) (hΨdiff i t ⟨ht.1.le, ht.2.le⟩)
      (by simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        hΨderiv i t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨z, hz, hφ⟩ := RicciFlow.Analysis.surjOn_square_of_quarter_approx_id
      happ (hΨcenter i t ⟨ht.1.le, ht.2.le⟩) b (by
        intro j
        by_cases hj : j = 0
        · simpa only [b, PiLp.toLp_apply, ite_eq_left hj] using abs_le.mpr ⟨hs.1.le, hs.2.le⟩
        · simpa only [b, PiLp.toLp_apply, ite_eq_right hj] using abs_le.mpr ⟨ha.1.le, ha.2.le⟩)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (0 : Fin 2)) hφ
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (1 : Fin 2)) hφ
    refine ⟨Ψ i t z, ?_, ?_, hΨpotential i t ⟨ht.1.le, ht.2.le⟩ z hz⟩
    · simpa [φ, b, PiLp.toLp_apply] using h0
    · simpa [φ, b, PiLp.toLp_apply] using h1
  obtain ⟨z, hzwitness, hzgood⟩ := exists_all_row_regular_fibers_eventually_good
    (I := I4) (n := 2) (M := fun i => (X i).data.M)
    g4 (fun i => y i 0) (fun i => y i 1) f w (fun _ => 0) Good F₀
    (by simpa only [zero_sub] using fun i t ht => hcoord i 0 t ht)
    (by simpa only [zero_sub] using fun i t ht => hcoord i 1 t ht)
    (by simpa only [zero_sub] using hw) (by simpa only [zero_sub] using hdisk)
    B hB hsmall (by simpa only [zero_sub] using hbad)
    (by simpa only [zero_sub] using fun i => (hmacro i).1)
    (by simpa only [zero_sub] using fun i => (hmacro i).2)
  exact ⟨e, z, hzwitness, hzgood⟩

end RicciFlow.Bamler.Structure
