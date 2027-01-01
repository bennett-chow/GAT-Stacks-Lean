/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPointChildren
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Child (1a) of Claim `Cl_x_p_i_existence`: the near set has bounded volume

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7221–7224. Proof of the frozen `WeakBckwdsDevKernelNearVolumeStatement`
(`WeakBckwdsDevFarPointChildren.lean`).

If `q` is not `A`-far at the slice `t`, Kantorovich–Rubinstein gives
`W₁^{t}(ν_{x,T}, ν_{q,T}) ≤ max A 0`. If moreover `d_T(q, z) < 1`, backward `W₁` contraction
from the Dirac pair at `T` gives `W₁^{t}(ν_{q,T}, ν_{z,T}) < 1`, and contraction from `t` down
to `T - 2` puts `(z, T)` in the transport neighborhood `P*(x, T; max A 0 + 1, 2, 0)`. Its
time-`T` slice has volume at most the transport-slice constant times `exp 𝒩 ≤ 1`, because the
past buffer `1` is available once `kernelStart ≤ T - 3` and the pointed Nash entropy is
nonpositive.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The Ricci flow inequality for backward `W₁` contraction on the regular kernel slab. -/
theorem ClosedUnitRicciSource.superRicci_of_regular (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s r : ℝ}
    (hs : X.kernelStart ≤ s) (hr : r ≤ X.time) :
    ∀ w ∈ Ioo s r, ∀ (z : X.data.M) (v : TangentSpace 𝓘(ℝ, E) z),
      -2 * ricciTensor (X.data.S.base.metric w) z v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner z v v) w := by
  intro w hw z v
  have hwreg : w ∈ X.domain.regular := hreg ⟨(hs.trans hw.1.le), hw.2.le.trans hr⟩
  have hh := (metricDerivAt X.data.S X.data.isSolution ⟨w, hwreg⟩ z v v).deriv
  simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using hh.symm.le

/-- **Transport bound for the near set.** If `q` is not `A`-far at the slice `t` and
`d_T(q, z) < 1`, then at every earlier admitted time `s ≤ t` the conjugate kernels at
`(x, T)` and `(z, T)` are `W₁`-closer than `max A 0 + 1`. -/
theorem weakBckwdsDev_wassersteinOne_lt_of_not_far (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s t A : ℝ}
    (has : X.kernelStart ≤ s) (hst : s ≤ t) (htT : t ≤ X.time) {q z : X.data.M}
    (hq : ¬ WeakBckwdsDevKernelFar X t A q)
    (hz : weakBckwdsDevDist X X.time q z < 1) :
    (riemannianWassersteinOne (X.data.S.base.metric s)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has
        (hst.trans htT) le_rfl X.data.basepoint)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has
        (hst.trans htT) le_rfl z)).toReal < max A 0 + 1 := by
  let g := X.data.S.base.metric
  have hK := X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hat : X.kernelStart ≤ t := has.trans hst
  -- contraction from `t` down to `s`
  have h1 := hK.wassersteinOne_two_poles_toReal_mono hg has hst htT le_rfl htT le_rfl
    (X.superRicci_of_regular hreg has htT) X.data.basepoint z
  -- triangle at `t`
  have h2 := riemannianWassersteinOne_toReal_triangle (g t)
    (conjugateKernelProbability g X.kernel hK hat htT le_rfl X.data.basepoint)
    (conjugateKernelProbability g X.kernel hK hat htT le_rfl q)
    (conjugateKernelProbability g X.kernel hK hat htT le_rfl z)
  -- the Dirac pair at `T`
  have h3 := hK.wassersteinOne_two_poles_toReal_mono hg hat htT le_rfl le_rfl le_rfl le_rfl
    (X.superRicci_of_regular hreg hat le_rfl) q z
  rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac] at h3
  have h3' : (riemannianWassersteinOne (g t)
      (conjugateKernelProbability g X.kernel hK hat htT le_rfl q)
      (conjugateKernelProbability g X.kernel hK hat htT le_rfl z)).toReal < 1 :=
    lt_of_le_of_lt h3 hz
  -- Kantorovich–Rubinstein at `t`
  have hfin : ∀ a b : X.data.M, riemannianEDistOf (g t) a b ≠ ⊤ := by
    intro a b
    rw [← riemannianWassersteinOne_dirac_dirac]
    exact riemannianWassersteinOne_ne_top _ _ _
  have h4 : riemannianWassersteinOne (g t)
      (conjugateKernelProbability g X.kernel hK hat htT le_rfl q)
      (conjugateKernelProbability g X.kernel hK hat htT le_rfl X.data.basepoint) ≤
      ENNReal.ofReal (max A 0) := by
    rw [riemannianWassersteinOne_le_iff_lipschitz]
    intro f hf
    have hlip : ∀ a b, |f a - f b| ≤ weakBckwdsDevDist X t a b := by
      intro a b
      have he := hf a b
      rw [edist_dist, Real.dist_eq] at he
      have := ENNReal.toReal_mono (hfin a b) he
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at this
    have hlt : (∫ w, f w ∂(conjugateKernelMeasure g X.kernel X.time q t)) -
        ∫ w, f w ∂(conjugateKernelMeasure g X.kernel X.time X.data.basepoint t) < A := by
      by_contra hge
      exact hq ⟨f, hlip, not_lt.mp hge⟩
    simp only [coe_conjugateKernelProbability]
    exact ENNReal.ofReal_le_ofReal (hlt.le.trans (le_max_left _ _))
  have h4' := ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) h4
  rw [riemannianWassersteinOne_comm] at h4'
  linarith

/-- **The near set of one row has bounded slice volume.** -/
theorem weakBckwdsDev_near_volume_le (X : ClosedUnitRicciSource.{u} E)
    (hn : 0 < Module.finrank ℝ E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ X.time - 3) {t : ℝ} (ht : X.time - t ∈ Icc (1 : ℝ) 2) (A : ℝ) :
    sliceVolume X.data.S.base.metric X.time
      {z | ∃ q, ¬ WeakBckwdsDevKernelFar X t A q ∧
        weakBckwdsDevDist X X.time q z < 1} ≤
      ENNReal.ofReal (transportSliceVolumeConstant (Module.finrank ℝ E) (max A 0 + 1) 2 0 1) := by
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  let g := X.data.S.base.metric
  have hK := X.isKernel
  have hab : X.kernelStart ≤ X.time := by linarith
  have hS := X.data.isSolution
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  let p : SlabPoint X.data.M X.kernelStart X.time :=
    (X.data.basepoint, ⟨X.time, hab, le_rfl⟩)
  let t' : Icc X.kernelStart X.time := ⟨X.time, hab, le_rfl⟩
  have hA : (0 : ℝ) ≤ max A 0 + 1 := by positivity
  have hvol := volume_transportNeighborhood_slice_le_entropy X.data.S hS hK hg hflow hcarrier p
    (r := 1) (A := max A 0 + 1) (Tminus := 2) (Tplus := 0) one_pos hA (by norm_num) one_pos
    (by simp only [p, one_pow, mul_one]; linarith) hn t'
  simp only [one_pow, mul_one] at hvol
  rw [Function.update_of_ne (by norm_num : (2 : ℝ) ≠ 0)] at hvol
  have hN : pointedNashEntropy X.data.S.family.metric X.kernel (X.time - 2) X.time
      X.data.basepoint ≤ 0 :=
    pointedNashEntropy_nonpos X.data.S hS hK hg le_rfl hflow hcarrier
      ⟨by norm_num, by linarith⟩ X.data.basepoint
  have he : Real.exp (pointedNashEntropy X.data.S.family.metric X.kernel (X.time - 2) X.time
      X.data.basepoint) ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hC := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E) (max A 0 + 1) 2 0
    one_pos
  have hbound := hvol.trans
    ((mul_le_mul_of_nonneg_left he (zero_lt_one.trans hC).le).trans_eq (mul_one _))
  have hsub : {z | ∃ q, ¬ WeakBckwdsDevKernelFar X t A q ∧
      weakBckwdsDevDist X X.time q z < 1} ⊆
      {y : X.data.M | (y, t') ∈ transportNeighborhood g X.kernel hK p (max A 0 + 1) 2 0} := by
    rintro z ⟨q, hq, hz⟩
    have has : X.kernelStart ≤ X.time - 2 := by linarith
    have hst : X.time - 2 ≤ t := by linarith [ht.2]
    have htT : t ≤ X.time := by linarith [ht.1]
    exact ⟨has, by linarith, by linarith, by linarith,
      weakBckwdsDev_wassersteinOne_lt_of_not_far X hreg has hst htT hq hz⟩
  let : IsFiniteMeasure (sliceVolume g X.time) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  refine (measure_mono hsub).trans ?_
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

/-- **Child (1a) proved: the near set has bounded volume** (Bamler III, lines 7221–7224). -/
theorem weakBckwdsDevKernelNearVolume :
    WeakBckwdsDevKernelNearVolumeStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht A
  refine ⟨transportSliceVolumeConstant n (max A 0 + 1) 2 0 1, ?_⟩
  filter_upwards [hrows.window_tendsto.eventually_ge_atTop 3] with i hi
  have hks : (X i).kernelStart ≤ (X i).time - 3 := by linarith [hrows.kernel_start i]
  have h := weakBckwdsDev_near_volume_le (X i) (by omega) (hrows.regular i) hks (ht i) A
  rwa [hdim] at h

end RicciFlow.Bamler.Structure
