/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550SliceGreenZeroSplit
import RicciFlow.Bamler.Structure.Thm1550ManifoldGreenHessZeroProof

/-! # Theorem 15.50 (v), child (8b-1): the slice integral in one chart slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (`dν = K dg` on `ℛ_u`). This file proves child (8b-1)
`Thm1550SliceGreenChartStatement` (`Thm1550SliceGreenZeroSplit.lean`).

Proof. Write `c_s` for the slice map of `c` at `s`, `P` for the chart pairing
`⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩_{g'_s}` and `k = K(x; c_s ·)`.

* Off the compact `c_s(tsupp (Φ ∘ c_s))` the slice pairing vanishes: in any chart through such a
  point `Φ` is `0` nearby (`Φ = 0` off `c_s(M')` by hypothesis), and the pairing is read in that
  chart (`thm1550LinePairingChartEq`); off `ℛ_s` it is the junk `0`.
* So the slice integral is an integral over `range c_s`, i.e. against `c_s^* ν = k dg'_s`
  (`MeasurableEmbedding.map_comap`, `comap_kernel_eq_withDensity_regularPartHeatKernel`), of
  `P / k`; and `k · (P / k) = P` pointwise (where `k < ε`, `Φ ∘ c_s = 0` nearby, so `P = 0`).
* `P` is continuous with compact support, hence integrable.

With child (8a) (`thm1550ManifoldGreenHessZero`) this leaves leaf 8 and Theorem 15.50 (v) on
child (8b-2) `Thm1550SliceGreenPartitionStatement` (and (b-i-2-P) for 15.50 (v)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf borelSpace_borelOf

/-- The chart pairing vanishes where the first function is locally zero. -/
theorem thm1550SGC_pairing_eq_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {f h : M → ℝ} {q : M}
    (hf : f =ᶠ[𝓝 q] fun _ => (0 : ℝ)) :
    g.inner q (gradientFun g f q) (gradientFun g h q) = 0 := by
  have h0 : gradientFun g f q = 0 := by
    apply gradientFun_eq_zero_of_mfderiv_eq_zero
    rw [hf.mfderiv_eq (I := 𝓡 d) (I' := 𝓘(ℝ, ℝ))]
    simp
  rw [h0]
  simp

/-- **Child (8b-1), proved: the slice integral of a test function supported in one chart
slice** is the chart integral of the gradient pairing. -/
theorem thm1550SliceGreenChart : Thm1550SliceGreenChartStatement.{u} := by
  classical
  intro I F hI hIl hcompat a x s hsx hsxl has hs0 Φ Y ε hε hΦε hsm c hc hcs hΦr
  have := c.t2Space
  set ν := F.kernel s x.time hsx x.point with hν
  set g := c.metric s with hg
  set Φc : c.Carrier → ℝ := fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩)) with hΦc
  set Yc : c.Carrier → ℝ := fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩)) with hYc
  set P : c.Carrier → ℝ := fun q => g.inner q (gradientFun g Φc q) (gradientFun g Yc q)
    with hP
  let cs : c.Carrier → F.Slice s := c.slice ⟨s, hc.1⟩
  have hacc : IsLeftAccumulationTime I (s : ℝ) :=
    isLeftAccumulationTime_of_leftOpen hI hIl (c.times_subset hc.1)
  have hemb : MeasurableEmbedding cs :=
    c.measurableEmbedding_slice_of_leftAccumulation ⟨s, hc.1⟩ hacc
  have hcsc : ∀ (c' : F.RegularChart) (t' : c'.times), Continuous (c'.slice t') :=
    fun c' t' => c'.continuous_slice_of_lipschitz t'
  -- the chart pairing and the heat kernel along the chart slice
  have hchart : ∀ q, thm1550LinePairing F a Φ Y s ⟨s, cs q⟩ = P q := fun q =>
    thm1550LinePairingChartEq F hI hIl hcompat a s has hs0 Φ Y hsm c hc q
  have hsφ : (s : ℝ) ∈ c.kernelTimes x.time :=
    c.mem_kernelTimes_of_mem_nhdsWithin hI hc.2 (c.times_subset hc.1) x.time.2 hsxl
  set k : c.Carrier → ℝ := c.kernelDensity x s with hkdef
  have hk : ∀ q, F.regularPartHeatKernel x ⟨s, cs q⟩ = k q := fun q =>
    regularPartHeatKernel_toSpaceTime_eq hI hIl c x hc hsxl q
  have hkc : Continuous k := c.continuous_kernelDensity x hsφ
  have hk0 : ∀ q, 0 ≤ k q := c.kernelDensity_nonneg x hsφ
  -- the pairing vanishes where `Φ ∘ c_s` is locally zero
  have hP0 : ∀ q, Φc =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) → P q = 0 := fun q hq =>
    thm1550SGC_pairing_eq_zero g hq
  -- the compact support and its image
  set C := tsupport Φc with hC
  have hCc : IsCompact C := hcs
  set D : Set (F.Slice s) := cs '' C with hD
  have hDc : IsClosed D := (hCc.image (hcsc c ⟨s, hc.1⟩)).isClosed
  -- `Φ = 0` on the slice off `D`
  have hΦD : ∀ z : F.Slice s, z ∉ D → Φ ⟨s, z⟩ = 0 := by
    intro z hz
    by_cases hzr : z ∈ range cs
    · obtain ⟨q, rfl⟩ := hzr
      have hq : q ∉ C := fun hq => hz ⟨q, hq, rfl⟩
      exact (image_eq_zero_of_notMem_tsupport hq : Φc q = 0)
    · refine hΦr z ?_
      rintro ⟨q, hq⟩
      exact hzr ⟨q, (c.eq_slice_of_toSpaceTime_eq (p := (q, ⟨s, hc.1⟩)) (t := ⟨s, hc.1⟩)
        hq).2⟩
  -- the slice pairing vanishes off `D`
  have hkey : ∀ (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes) (p' : c'.Carrier),
      c'.slice ⟨s, hc'.1⟩ p' ∉ D →
      thm1550LinePairing F a Φ Y s (c'.toSpaceTime (p', ⟨s, hc'.1⟩)) = 0 := by
    intro c' hc' p' hp'
    rw [thm1550LinePairingChartEq F hI hIl hcompat a s has hs0 Φ Y hsm c' hc' p']
    apply thm1550SGC_pairing_eq_zero
    have hU : IsOpen ((c'.slice ⟨s, hc'.1⟩) ⁻¹' Dᶜ) := hDc.isOpen_compl.preimage (hcsc c' _)
    filter_upwards [hU.mem_nhds hp'] with q hq
    exact hΦD _ hq
  have hzero : ∀ y : F.Slice s, y ∉ D → thm1550LinePairing F a Φ Y s ⟨s, y⟩ = 0 := by
    intro y hy
    by_cases hreg : ∃ (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes) (p' : c'.Carrier),
        c'.toSpaceTime (p', ⟨s, hc'.1⟩) = ⟨s, y⟩
    · obtain ⟨c', hc', p', hp'⟩ := hreg
      have h2 := (c'.eq_slice_of_toSpaceTime_eq (p := (p', ⟨s, hc'.1⟩))
        (t := ⟨s, hc'.1⟩) hp').2
      rw [← hp']
      refine hkey c' hc' p' fun hD' => hy ?_
      rw [← h2]
      exact hD'
    · have hn : ¬ ∃ (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes) (p' : c'.Carrier),
          (∀ q, c'.toSpaceTime (q, ⟨s, hc'.1⟩) ∈ thm1550Reg F a) ∧
            c'.toSpaceTime (p', ⟨s, hc'.1⟩) = ⟨s, y⟩ :=
        fun ⟨c', hc', p', _, hp'⟩ => hreg ⟨c', hc', p', hp'⟩
      unfold thm1550LinePairing
      exact dite_eq_right hn
  -- the integrand
  set f : F.Slice s → ℝ := fun y =>
    thm1550LinePairing F a Φ Y s ⟨s, y⟩ / F.regularPartHeatKernel x ⟨s, y⟩ with hf
  have hsupp : ∀ y, y ∉ range cs → f y = 0 := by
    intro y hy
    have hyD : y ∉ D := fun h => hy (image_subset_range _ _ h)
    simp only [hf, hzero y hyD, zero_div]
  have hfcs : ∀ q, k q * f (cs q) = P q := by
    intro q
    simp only [hf]
    rw [hchart q, hk q]
    rcases (hk0 q).eq_or_lt with hq0 | hq0
    · have hev : Φc =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
        have hO : IsOpen {q' | k q' < ε} := isOpen_lt hkc continuous_const
        filter_upwards [hO.mem_nhds (show k q < ε by rw [← hq0]; exact hε)] with q' hq'
        exact hΦε (cs q') (by rw [hk q']; exact hq')
      rw [hP0 q hev, ← hq0, zero_mul]
    · rw [mul_div_cancel₀ _ hq0.ne']
  -- transfer to the chart
  have hcomap : Measure.comap cs ν =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier g).withDensity
        fun q => ENNReal.ofReal (k q) := by
    refine (comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c x hc hsxl).trans ?_
    congr 1
    funext q
    exact congrArg ENNReal.ofReal (regularPartHeatKernel_toSpaceTime_eq hI hIl c x hc hsxl q)
  have hkm : Measurable fun q => ENNReal.ofReal (k q) := hkc.measurable.ennreal_ofReal
  have hklt : ∀ᵐ q ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier g),
      ENNReal.ofReal (k q) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hsmul : (fun q => (ENNReal.ofReal (k q)).toReal • f (cs q)) = P := by
    funext q
    rw [ENNReal.toReal_ofReal (hk0 q), smul_eq_mul, hfcs q]
  -- `P` is integrable
  have hPc : Continuous P :=
    thm1550_continuous_inner_gradientFun g (hsm c hc).1 (hsm c hc).2
  have hPs : HasCompactSupport P := by
    refine hcs.mono' fun q hq => ?_
    by_contra hqC
    exact hq (hP0 q (notMem_tsupport_iff_eventuallyEq.1 hqC))
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hPi : Integrable P (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier g) :=
    hPc.integrable_of_hasCompactSupport hPs
  have hsuppf : Function.support f ⊆ range cs := fun y hy => by
    by_contra h
    exact hy (hsupp y h)
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_iff_integrable_of_support_subset hsuppf, IntegrableOn,
      ← hemb.map_comap, hemb.integrable_map_iff, hcomap,
      integrable_withDensity_iff_integrable_smul' hkm hklt]
    change Integrable (fun q => (ENNReal.ofReal (k q)).toReal • f (cs q)) _
    rw [hsmul]
    exact hPi
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← hemb.map_comap,
      hemb.integral_map, hcomap, integral_withDensity_eq_integral_toReal_smul hkm hklt, hsmul]

/-- **Leaf 8, `Thm1550SliceGreenZeroStatement`, over child (8b-2) alone**: (8a) and (8b-1) are
proved. -/
theorem thm1550SliceGreenZero_of_partition (hP : Thm1550SliceGreenPartitionStatement.{u}) :
    Thm1550SliceGreenZeroStatement.{u} :=
  thm1550SliceGreenZero_of_children thm1550ManifoldGreenHessZero thm1550SliceGreenChart hP

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over (8b-2) and (b-i-2-P)**: (8a) and
(8b-1) are proved. -/
theorem thm1550Completeness_of_partition_pointBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hkp : Thm1550LineKernelDerivPointBoundStatement.{u})
    (hP : Thm1550SliceGreenPartitionStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZeroChildren_pointBound hkp thm1550ManifoldGreenHessZero
    thm1550SliceGreenChart hP

end RicciFlow.Bamler.Structure
