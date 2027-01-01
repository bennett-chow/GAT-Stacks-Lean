/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPointClosed
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarInitialGeometry

/-! # (1‴) early far points, proved (job J729)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_p_i_existence`, lines 7213–7238, at `t* = T - 133`. Target: the frozen
(1‴) `WeakBckwdsDevEarlyFarPointStatement` (`WeakBckwdsDevSlabFarLimitEarlyFarRedesign.lean`).

*Over-strength check.* (1‴) cannot be obtained from the frozen (1) `weakBckwdsDevFarPoint`
and the proved bridges, since those bridges move far-ness forward in time only
(`weakBckwdsDevKernelFar_of_earlier`). It is still true, and the source's argument proves it
directly: the slice of the Kantorovich–Rubinstein test enters the proof of (1) only through
child (1a), the volume bound of the near set. This file reproves (1a) at slice age `133` and
copies the packing glue `weakBckwdsDevFarPoint_of_children`, citing the proved children
(1b) `weakBckwdsDevChartZero` and (1c) `weakBckwdsDevChartBalls`, which do not involve the
slice.

* `weakBckwdsDev_near_volume_le_of_age`: for `0 < τ` and `kernelStart ≤ T - (τ + 1)`, the
  unit `d_T`-thickening of the points that are not `A`-far at `T - τ` lies in the time-`T`
  slice of `P*(x, T; max A 0 + 1, τ, 0)`, whose volume is at most the transport-slice
  constant (past buffer `1`, Nash entropy `≤ 0`). This is `weakBckwdsDev_near_volume_le`
  with the slice age `τ` in place of `T - t ∈ [1, 2]`.
* `weakBckwdsDevEarlyFarPoint`: (1‴), with `τ = 133`, valid once `Dᵢ ≥ 134`.
* `weakBckwdsFlatDevelopmentWA_of_bandSixLeavesEarlyFar`: the top closer with (1‴) filled.

No `hstar`, no `NashRow*` input, no `hessTensorAt`, no `Box216BridgeTransport`; none of the
chain nodes SC / SC-a / FX / WC1 / WC2 / PW-* / K′ / D / D-K / K1 / K1-a /
`LemWeakBckwdsPseudo` / CurvBall is used by (1‴).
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

/-- **The near set at slice age `τ` has bounded slice volume** (Bamler III, lines 7221–7224, at
`t* = T - τ`). If `q` is not `A`-far at `T - τ` and `d_T(q, z) < 1`, then `(z, T)` lies in
`P*(x, T; max A 0 + 1, τ, 0)`; its time-`T` slice has volume at most the transport-slice
constant, because the past buffer `1` is available and the pointed Nash entropy is
nonpositive. -/
theorem weakBckwdsDev_near_volume_le_of_age (X : ClosedUnitRicciSource.{u} E)
    (hn : 0 < Module.finrank ℝ E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {τ : ℝ} (hτ : 0 < τ)
    (hks : X.kernelStart ≤ X.time - (τ + 1)) (A : ℝ) :
    sliceVolume X.data.S.base.metric X.time
      {z | ∃ q, ¬ WeakBckwdsDevKernelFar X (X.time - τ) A q ∧
        weakBckwdsDevDist X X.time q z < 1} ≤
      ENNReal.ofReal
        (transportSliceVolumeConstant (Module.finrank ℝ E) (max A 0 + 1) τ 0 1) := by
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
    (r := 1) (A := max A 0 + 1) (Tminus := τ) (Tplus := 0) one_pos hA hτ.le one_pos
    (by simp only [p, one_pow, mul_one]; linarith) hn t'
  simp only [one_pow, mul_one] at hvol
  rw [Function.update_of_ne hτ.ne'] at hvol
  have hN : pointedNashEntropy X.data.S.family.metric X.kernel (X.time - τ) X.time
      X.data.basepoint ≤ 0 :=
    pointedNashEntropy_nonpos X.data.S hS hK hg le_rfl hflow hcarrier
      ⟨hτ, by linarith⟩ X.data.basepoint
  have he : Real.exp (pointedNashEntropy X.data.S.family.metric X.kernel (X.time - τ) X.time
      X.data.basepoint) ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hC := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E) (max A 0 + 1) τ 0
    one_pos
  have hbound := hvol.trans
    ((mul_le_mul_of_nonneg_left he (zero_lt_one.trans hC).le).trans_eq (mul_one _))
  have hsub : {z | ∃ q, ¬ WeakBckwdsDevKernelFar X (X.time - τ) A q ∧
      weakBckwdsDevDist X X.time q z < 1} ⊆
      {y : X.data.M | (y, t') ∈ transportNeighborhood g X.kernel hK p (max A 0 + 1) τ 0} := by
    rintro z ⟨q, hq, hz⟩
    have has : X.kernelStart ≤ X.time - τ := by linarith
    exact ⟨has, by linarith, by linarith, by linarith,
      weakBckwdsDev_wassersteinOne_lt_of_not_far X hreg has le_rfl (by linarith) hq hz⟩
  let : IsFiniteMeasure (sliceVolume g X.time) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  refine (measure_mono hsub).trans ?_
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

/-- **(1‴) PROVED: early far points** (Bamler III, `Cl_x_p_i_existence`, lines 7213–7238, at
`t* = T - 133`). The packing glue of `weakBckwdsDevFarPoint_of_children`, copied, with the
near-set volume bound `weakBckwdsDev_near_volume_le_of_age` at `τ = 133` (eventually
`Dᵢ ≥ 134`) in place of child (1a), and the proved children (1b) and (1c). Given `A`, take
`N` with `c N > max C 0`; the points `wₖ = 3k e₁`, `k < N`, move by (1b) to zeros `zₖ` of `yᵢ`,
still `2`-separated; by (1c) their unit balls have volume `≥ c N` and lie within
`R = 2(3N + 1) + 1` of `xᵢ`. If none were `A`-far at `T - 133`, these balls would lie in the
near set, of volume `≤ C < c N`. -/
theorem weakBckwdsDevEarlyFarPoint : WeakBckwdsDevEarlyFarPointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows _ _ A
  have hC : ∀ᶠ i in atTop, sliceVolume (X i).data.S.base.metric (X i).time
      {z | ∃ q, ¬ WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A q ∧
        weakBckwdsDevDist (X i) (X i).time q z < 1} ≤
      ENNReal.ofReal (transportSliceVolumeConstant n (max A 0 + 1) 133 0 1) := by
    filter_upwards [hrows.window_tendsto.eventually_ge_atTop 134] with i hi
    have hks : (X i).kernelStart ≤ (X i).time - (133 + 1) := by
      linarith [hrows.kernel_start i]
    have h := weakBckwdsDev_near_volume_le_of_age (X i) (by omega) (hrows.regular i)
      (by norm_num) hks A
    rwa [hdim] at h
  set C := transportSliceVolumeConstant n (max A 0 + 1) 133 0 1
  obtain ⟨c, hc0, hcR⟩ := weakBckwdsDevChartBalls n hdim h2n Y X D ε y U ψ hrows
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max C 0 < c * N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / c)
    exact ⟨N, by rwa [div_lt_iff₀ hc0, mul_comm] at hN⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hnorm : ∀ a : ℝ, ‖a • e‖ = |a| := by
    intro a
    rw [norm_smul, Real.norm_eq_abs]
    simp [e]
  let w : Fin N → EuclideanSpace ℝ (Fin n) := fun k => (3 * ((k : ℕ) : ℝ)) • e
  have hwn : ∀ k : Fin N, ‖w k‖ ≤ 3 * N := by
    intro k
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast k.2.le
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    change ‖(3 * ((k : ℕ) : ℝ)) • e‖ ≤ 3 * N
    rw [hnorm, abs_of_nonneg (by positivity)]
    linarith
  have hwsep : ∀ k l : Fin N, k ≠ l → 3 ≤ ‖w k - w l‖ := by
    intro k l hkl
    have hkl' : (k : ℕ) ≠ l := Fin.val_ne_of_ne hkl
    change 3 ≤ ‖(3 * ((k : ℕ) : ℝ)) • e - (3 * ((l : ℕ) : ℝ)) • e‖
    rw [← sub_smul, hnorm]
    rcases Nat.lt_or_gt_of_ne hkl' with h | h
    · have h' : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  have hw0 : ∀ (k : Fin N) (j : Fin (n - 2)), w k ⟨j.1 + 2, by omega⟩ = 0 := by
    intro k j
    simp [w, e]
  refine ⟨2 * (3 * (N : ℝ) + 1) + 1, ?_⟩
  filter_upwards [hC, weakBckwdsDevChartZero n hdim h2n Y X D ε y U ψ hrows (3 * N),
    hcR (3 * (N : ℝ) + 1)] with i hCi hbi hci
  have hz : ∀ k : Fin N, ∃ z : EuclideanSpace ℝ (Fin n), ‖z - w k‖ ≤ 1 / 2 ∧
      ∀ j, y i j (X i).time (ψ i z) = 0 := fun k => hbi (w k) (hwn k) (hw0 k)
  choose z hzw hzy using hz
  have hzn : ∀ k, ‖z k‖ ≤ 3 * (N : ℝ) + 1 := by
    intro k
    have h1 : ‖z k‖ ≤ ‖z k - w k‖ + ‖w k‖ := norm_le_norm_sub_add _ _
    linarith [hzw k, hwn k]
  have hzsep : ∀ k l, k ≠ l → 2 ≤ ‖z k - z l‖ := by
    intro k l hkl
    have h1 : w k - w l = (w k - z k) + (z k - z l) + (z l - w l) := by abel
    have h2 : ‖w k - w l‖ ≤ ‖w k - z k‖ + ‖z k - z l‖ + ‖z l - w l‖ := by
      rw [h1]
      exact norm_add₃_le
    have h3 : ‖w k - z k‖ ≤ 1 / 2 := by rw [norm_sub_rev]; exact hzw k
    linarith [hwsep k l hkl, hzw l]
  obtain ⟨hdist, hvol⟩ := hci N z hzn hzsep
  by_contra hno
  have hnf : ∀ k, ¬ WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (ψ i (z k)) :=
    fun k hk => hno ⟨ψ i (z k), hdist k, hk, hzy k⟩
  have hsub : {v | ∃ k, weakBckwdsDevDist (X i) (X i).time (ψ i (z k)) v < 1} ⊆
      {v | ∃ q, ¬ WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A q ∧
        weakBckwdsDevDist (X i) (X i).time q v < 1} := by
    rintro v ⟨k, hk⟩
    exact ⟨ψ i (z k), hnf k, hk⟩
  have hle := hvol.trans ((measure_mono hsub).trans hCi)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left C 0]
  · linarith [le_max_right C 0]

/-- **hDevWA over the early-far leaves, (T‴) and (1‴) filled.** J724's
`weakBckwdsFlatDevelopmentWA_of_bandSevenLeavesEarlyFar` with the proved (1‴): open binders hB2,
hsv_band, (b-1‴), (BM′), hB3c and hKSL. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandSixLeavesEarlyFar
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSevenLeavesEarlyFar hB2 hsb hFS hBM hB3c hKSL
    weakBckwdsDevEarlyFarPoint

end RicciFlow.Bamler.Structure
