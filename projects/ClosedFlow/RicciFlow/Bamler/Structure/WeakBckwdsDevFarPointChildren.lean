/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChildren

/-! # Child (1) of the flat development, Claim `Cl_x_p_i_existence`: frozen split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_p_i_existence`, lines 7213–7238. The target is the frozen
`WeakBckwdsDevFarPointStatement` (`WeakBckwdsDevChildren.lean`, child (1)): for every `A`
there is `R` such that for large `i` some `q` has `d_{Tᵢ}(xᵢ, q) ≤ R`, is `A`-far from `xᵢ`
in kernel `W₁` at the slice `tᵢ` (`WeakBckwdsDevKernelFar`), and has `yᵢ(q, Tᵢ) = 0`.

The source argues by packing: the set `Sᵢ` of points `W₁`-close to `xᵢ`, thickened by `1`,
has bounded volume (`P*`-volume bound), while hypothesis (v) supplies many disjoint unit
balls centred on `{yᵢ = 0}` near `xᵢ`. The split follows this exactly:

* (1a) `WeakBckwdsDevKernelNearVolumeStatement` (lines 7221–7224): the unit `d_{Tᵢ}`-thickening
  of the points that are *not* `A`-far has `g_{Tᵢ}`-volume at most `C(A)`, eventually;
* (1b) `WeakBckwdsDevChartZeroStatement` (line 7229, "`yᵢ(x'ᵢ, 0) = 0`"): every point of the
  plane `ℝ² × {0}` in a fixed ball is within `1/2` of a chart point on which `yᵢ = 0`,
  eventually;
* (1c) `WeakBckwdsDevChartBallsStatement` (lines 7230–7231): for `2`-separated chart points
  in a fixed ball, eventually the chart images are at `d_{Tᵢ}`-distance at most `2R + 1`
  from `xᵢ` and the union of their unit `d_{Tᵢ}`-balls has volume at least `c` per point.

`weakBckwdsDevFarPoint_of_children` closes the frozen statement over (1a)–(1c). The points
used are `3k e₁`, `k < N`, on a line: the source's `D²` growth is not needed, only `N` points
with `c N > C(A)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Child (1a): the near set has bounded volume** (Bamler III, lines 7221–7224, the bound
`|Sᵢ|₀ ≤ C(A)` and `B(x', 0, 1) ⊆ Sᵢ`). For every `A` there is `C` such that eventually the
set of points at `d_{Tᵢ}`-distance `< 1` from some point that is *not* `A`-far
(`¬ WeakBckwdsDevKernelFar (X i) (t i) A q`) has `g_{Tᵢ}`-volume at most `C`.

*Truth check (by hand).* If `q` is not `A`-far, every `1`-Lipschitz `h` for `d_{tᵢ}` has
`∫ h dν_q - ∫ h dν_{xᵢ} < A`, so `W₁^{tᵢ}(ν_{xᵢ}, ν_q) ≤ A` (Kantorovich–Rubinstein). For
`d_{Tᵢ}(q, z) < 1`, contraction of `W₁` under the conjugate heat flow gives
`W₁^{tᵢ}(ν_q, ν_z) ≤ d_{Tᵢ}(q, z) < 1`, hence `W₁^{tᵢ}(ν_{xᵢ}, ν_z) < A + 1`, and by monotonicity
once more `W₁^{Tᵢ-2}(ν_{xᵢ}, ν_z) < A + 1`, since `Tᵢ - 2 ≤ tᵢ`. So the set lies in the
time-`Tᵢ` slice of `P*(xᵢ, Tᵢ; A + 1, 2, 0)`. The `P*`-volume bound (HK paper, `Thm 9.8`) with
past buffer `1` (eventually `kernelStart ≤ Tᵢ - Dᵢ ≤ Tᵢ - 3`) and Nash entropy `≤ 0` bounds its
volume by a constant depending on `n` and `A` only.

*Route (≈ 250 lines).* KR form: `riemannianWassersteinOne_le_iff_lipschitz`
(`Geometry/Metric/WassersteinOne.lean`); contraction:
`IsEvolvingHeatKernel.wassersteinOne_two_poles_toReal_mono` (`TwoPoleWasserstein.lean`) with the
equal-time Dirac case `conjugateKernelDistance_same_time`; volume:
`volume_transportNeighborhoodOn_slice_le_entropy_of_pos_past` and `pointedNashEntropy_nonpos`
(as in `PStarSliceVolumeSource.lean`), on `J = Icc kernelStart time` with the Ricci flow from
`isSolution` and `WeakBckwdsRowHyps.regular`. Uses only (i)-free row data; no banned input. -/
def WeakBckwdsDevKernelNearVolumeStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ A : ℝ, ∃ C : ℝ, ∀ᶠ i in atTop,
    sliceVolume (X i).data.S.base.metric (X i).time
      {z | ∃ q, ¬ WeakBckwdsDevKernelFar (X i) (t i) A q ∧
        weakBckwdsDevDist (X i) (X i).time q z < 1} ≤ ENNReal.ofReal C

/-- **Child (1b): zeros of the splitting map near the plane** (Bamler III, line 7229,
"choose `x'ᵢ` with `(x'ᵢ, 0) → x'∞` and `yᵢ(x'ᵢ, 0) = 0`"). For every `R`, eventually every
`w ∈ ℝⁿ` with `‖w‖ ≤ R` and vanishing last `n - 2` coordinates is within `1/2` of a point `z`
with `yᵢ(ψᵢ z, Tᵢ) = 0`.

*Truth check (by hand).* On `K = B̄(0, R + 1)`, eventually `K ⊆ Uᵢ` and
`F(v) = (yᵢⱼ(Tᵢ, ψᵢ(w + ι v)))ⱼ = v + e(v)` on `v ∈ B̄(0, 1/2) ⊆ ℝ^{n-2}` (`ι` the inclusion
into the last `n - 2` coordinates), with `‖e‖ ≤ 1/8` and `‖De‖ ≤ 1/8` uniformly in `w`
(`SplitCoordinatesConverge` with `m = 0, 1`). Then `v ↦ -e(v)` maps `B̄(0, 1/2)` into itself and
is a contraction, so it has a fixed point `v`, i.e. `F(v) = 0`; take `z = w + ι v`. For
`n = 2` there is nothing to solve (`z = w`).

*Route (≈ 200 lines).* `SplitCoordinatesConverge` at `m = 0, 1` on `K`, the mean value
inequality (`Convex.norm_image_sub_le_of_norm_fderiv_le`) for the Lipschitz constant, and
`ContractingWith.exists_fixedPoint'` on the complete closed ball. Uses only `charts` and
`coordinates` of `WeakBckwdsRowHyps`. -/
def WeakBckwdsDevChartZeroStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ R : ℝ, ∀ᶠ i in atTop, ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ≤ R →
    (∀ j : Fin (n - 2), w ⟨j.1 + 2, by omega⟩ = 0) →
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z - w‖ ≤ 1 / 2 ∧ ∀ j, y i j (X i).time (ψ i z) = 0

/-- **Child (1c): chart points give distance control and volume** (Bamler III,
lines 7230–7231, "`B(x'ᵢ, 0, 1) ⊆ Sᵢ` … larger and larger sets of pairwise disjoint
`1`-balls"). There is `c > 0` such that for every `R`, eventually, for every family of
`2`-separated points `zₖ` of `B̄(0, R) ⊆ ℝⁿ`: `d_{Tᵢ}(xᵢ, ψᵢ zₖ) ≤ 2R + 1`, and the union of the
unit `d_{Tᵢ}`-balls about the `ψᵢ zₖ` has `g_{Tᵢ}`-volume at least `c · N`.

*Truth check (by hand).* Take `c = vol(B_{ℝⁿ}(0, 1/2)) / 2`. Eventually `B̄(0, R + 1) ⊆ Uᵢ` and
`ψᵢ* g_{Tᵢ}` is within a factor `1 ± δ` of `δ_ab` there (`EuclideanChartsConverge`, `m = 0`).
Then (with `ψᵢ 0 = xᵢ`) the image of the segment `[0, zₖ]` has length `≤ (1 + δ)‖zₖ‖ ≤ 2R + 1`;
likewise `ψᵢ(B(zₖ, 1/2)) ⊆ B_{Tᵢ}(ψᵢ zₖ, 1)`. The balls `B(zₖ, 1/2)` are disjoint (separation
`2`) and `ψᵢ` is injective on `Uᵢ`, so the images are disjoint, each of volume
`∫ √det(ψᵢ* g) ≥ (1 - δ)^{n/2} vol(B(0, 1/2)) ≥ c`. If `R < 0` the family is empty.

*Route (≈ 350 lines).* `EuclideanChartsConverge` at `m = 0`; curve length of `ψᵢ ∘ segment`
against `riemannianEDistOf`; the Riemannian volume of a chart image (as in
`ConvergenceChart.tendsto_volume_image_of_isCompact`, `PStarSliceVolumeConvergence.lean`, and
`sum_compact_chart_volume_le_sliceVolume_of_isOpen`); additivity over the disjoint images.
Uses only `charts` of `WeakBckwdsRowHyps`. -/
def WeakBckwdsDevChartBallsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, ∀ᶠ i in atTop,
    ∀ (N : ℕ) (z : Fin N → EuclideanSpace ℝ (Fin n)), (∀ k, ‖z k‖ ≤ R) →
      (∀ k l, k ≠ l → 2 ≤ ‖z k - z l‖) →
      (∀ k, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (ψ i (z k)) ≤
        2 * R + 1) ∧
      ENNReal.ofReal (c * N) ≤ sliceVolume (X i).data.S.base.metric (X i).time
        {w | ∃ k, weakBckwdsDevDist (X i) (X i).time (ψ i (z k)) w < 1}

/-! ## The closure -/

/-- **Claim `Cl_x_p_i_existence` over children (1a)–(1c).** Given `A`, take `C` from (1a) and
`c` from (1c), and `N` with `c N > max C 0`. The points `wₖ = 3k e₁`, `k < N`, lie in the
plane and in `B̄(0, 3N)`; (1b) moves them to `zₖ` with `yᵢ(ψᵢ zₖ) = 0`, still `2`-separated and
in `B̄(0, 3N + 1)`. By (1c) the `ψᵢ zₖ` are within `R = 2(3N + 1) + 1` of `xᵢ` and their unit
balls have volume `≥ c N`. If none were `A`-far, these balls would lie in the near set of
(1a), of volume `≤ C < c N`. -/
theorem weakBckwdsDevFarPoint_of_children
    (ha : WeakBckwdsDevKernelNearVolumeStatement.{u} E)
    (hb : WeakBckwdsDevChartZeroStatement.{u} E)
    (hc : WeakBckwdsDevChartBallsStatement.{u} E) :
    WeakBckwdsDevFarPointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht A
  obtain ⟨C, hC⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht A
  obtain ⟨c, hc0, hcR⟩ := hc n hdim h2n Y X D ε y U ψ hrows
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
  filter_upwards [hC, hb n hdim h2n Y X D ε y U ψ hrows (3 * N), hcR (3 * (N : ℝ) + 1)]
    with i hCi hbi hci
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
  have hnf : ∀ k, ¬ WeakBckwdsDevKernelFar (X i) (t i) A (ψ i (z k)) :=
    fun k hk => hno ⟨ψ i (z k), hdist k, hk, hzy k⟩
  have hsub : {v | ∃ k, weakBckwdsDevDist (X i) (X i).time (ψ i (z k)) v < 1} ⊆
      {v | ∃ q, ¬ WeakBckwdsDevKernelFar (X i) (t i) A q ∧
        weakBckwdsDevDist (X i) (X i).time q v < 1} := by
    rintro v ⟨k, hk⟩
    exact ⟨ψ i (z k), hnf k, hk⟩
  have hle := hvol.trans ((measure_mono hsub).trans hCi)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left C 0]
  · linarith [le_max_right C 0]

end RicciFlow.Bamler.Structure
