/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundChildren

/-! # Child (a2-iii-3c): `C^r` bounds of the chart coefficients from those of the jet, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.

`centredChartCoordCoeffAlgebra` proves `CentredChartCoordCoeffAlgebraStatement E`
(`CentredChartCoordCoeffBoundChildren.lean`). The jet `Jᵢ = (Gᵢ, ∂Gᵢ, τᵢ)` (`ccbJet`) takes values
in `CcbIdx d → ℝ`; `ccpA = ccbGA ∘ Jᵢ` and `ccpB = ccbGB ∘ Jᵢ` for fixed maps smooth on the open
set `{det G ≠ 0}` (`ccps_contDiffAt_inv`). The jets of `K` lie eventually in the compact set
`{G ∈ L, ‖J‖ ≤ D}`, and Faà di Bruno on a thickening of it (`ccb_comp_bound`, from
`norm_iteratedFDerivWithin_comp_le`) bounds the derivatives, with `‖Dʲ Jᵢ‖ ≤ D` from the
component bounds (`ccb_norm_iteratedFDeriv_pi_le`; for `∂G`,
`ccb_norm_iteratedFDeriv_fderiv_apply_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open Bamler
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic bounds -/

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A natural order of smoothness is below `∞`. -/
theorem ccb_nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

/-- **A bound on a pi-valued map from bounds on its components.** -/
theorem ccb_norm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {f : X → ι → ℝ} {x : X} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, ‖iteratedFDeriv ℝ j (fun y => f y i) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
  have hc : ∀ i, iteratedFDeriv ℝ j (fun y => f y i) x =
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j f x) := fun i =>
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left hf le_rfl
  have he : iteratedFDeriv ℝ j f x = ContinuousMultilinearMap.pi fun i =>
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j f x) := by
    ext m i
    rfl
  rw [he, ContinuousMultilinearMap.opNorm_pi, pi_norm_le_iff_of_nonneg hD]
  intro i
  rw [← hc i]
  exact h i

/-- **A directional derivative costs one derivative.** -/
theorem ccb_norm_iteratedFDeriv_fderiv_apply_le {f : X → ℝ} {x : X} {j : ℕ}
    (hf : ContDiffAt ℝ (j + 1) f x) (v : X) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have hd : ContDiffAt ℝ j (fderiv ℝ f) x := hf.fderiv_right_succ
  have hc := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hd le_rfl
  have hfun : (fun y => fderiv ℝ f y v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f := rfl
  rw [hfun, hc]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  gcongr
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact L.le_opNorm v

/-- **Faà di Bruno with a fixed outer map on a compact set.** For `g` smooth on an open `U` of a
finite dimensional space and a compact `L ⊆ U`, there is `C` with
`‖Dʳ (g ∘ f)(x)‖ ≤ r! C Dʳ` whenever `f` is `C^r` at `x`, `f x ∈ L` and `‖Dʲ f(x)‖ ≤ Dʲ` for
`1 ≤ j ≤ r`. -/
theorem ccb_comp_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hU : IsOpen U) {g : V → W} (hg : ContDiffOn ℝ ∞ g U) {L : Set V}
    (hL : IsCompact L) (hLU : L ⊆ U) (r : ℕ) :
    ∃ C : ℝ, ∀ (D : ℝ) (f : X → V) (x : X), ContDiffAt ℝ r f x → f x ∈ L →
      (∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j) →
      ‖iteratedFDeriv ℝ r (g ∘ f) x‖ ≤ r.factorial * C * D ^ r := by
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  have hKt : IsCompact (Metric.cthickening δ L) := hL.cthickening
  have hcont : ∀ j : ℕ, ContinuousOn (fun y => iteratedFDeriv ℝ j g y) U := by
    intro j
    refine (hg.continuousOn_iteratedFDerivWithin (m := j) (ccb_nat_le_infty j)
      hU.uniqueDiffOn).congr fun y hy => ?_
    exact (iteratedFDerivWithin_of_isOpen j hU hy).symm
  have hbd : ∀ j : ℕ, ∃ Cj : ℝ, ∀ y ∈ Metric.cthickening δ L, ‖iteratedFDeriv ℝ j g y‖ ≤ Cj :=
    fun j => hKt.exists_bound_of_continuousOn ((hcont j).mono hδU)
  choose Cj hCj using hbd
  refine ⟨∑ j ∈ Finset.range (r + 1), |Cj j|, fun D f x hf hxL hD => ?_⟩
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  have ht : IsOpen (Metric.thickening δ L) := Metric.isOpen_thickening
  have htU : Metric.thickening δ L ⊆ Metric.cthickening δ L :=
    Metric.thickening_subset_cthickening δ L
  have hs : IsOpen (interior u ∩ f ⁻¹' Metric.thickening δ L) :=
    (hfu.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior ht
  have hxs : x ∈ interior u ∩ f ⁻¹' Metric.thickening δ L :=
    ⟨mem_interior_iff_mem_nhds.2 hu, Metric.self_subset_thickening hδ L hxL⟩
  have hgt : ContDiffOn ℝ r g (Metric.thickening δ L) :=
    (hg.mono (htU.trans hδU)).of_le (ccb_nat_le_infty r)
  have hfs : ContDiffOn ℝ r f (interior u ∩ f ⁻¹' Metric.thickening δ L) :=
    hfu.mono (inter_subset_left.trans interior_subset)
  have hst : MapsTo f (interior u ∩ f ⁻¹' Metric.thickening δ L) (Metric.thickening δ L) :=
    fun y hy => hy.2
  have hC : ∀ i, i ≤ r → ‖iteratedFDerivWithin ℝ i g (Metric.thickening δ L) (f x)‖ ≤
      ∑ j ∈ Finset.range (r + 1), |Cj j| := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ht (hst hxs)]
    refine (hCj i (f x) (htU (hst hxs))).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun j => |Cj j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hD' : ∀ i, 1 ≤ i → i ≤ r →
      ‖iteratedFDerivWithin ℝ i f (interior u ∩ f ⁻¹' Metric.thickening δ L) x‖ ≤ D ^ i := by
    intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i hs hxs]
    exact hD i h1 h2
  have h := norm_iteratedFDerivWithin_comp_le hgt hfs le_rfl ht.uniqueDiffOn hs.uniqueDiffOn
    hst hxs hC hD'
  rwa [iteratedFDerivWithin_of_isOpen r hs hxs] at h

end Generic

/-! ## The jet and the coefficient maps -/

/-- The index set of the jet `(G_ab, ∂_l G_ab, τ_m)`. -/
abbrev CcbIdx (d : ℕ) : Type := (Fin d × Fin d) ⊕ ((Fin d × Fin d × Fin d) ⊕ Fin d)

/-- The metric matrix of a jet. -/
def ccbMat {d : ℕ} (v : CcbIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => v (Sum.inl (a, b))

/-- The leading coefficients `G⁻¹` of a jet. -/
def ccbGA {d : ℕ} (k l : Fin d) (v : CcbIdx d → ℝ) : ℝ :=
  (ccbMat v)⁻¹ k l

/-- The drift `-G^{ab} Γ^k_ab + G^{km} τ_m` of a jet. -/
def ccbGB {d : ℕ} (k : Fin d) (v : CcbIdx d → ℝ) : ℝ :=
  -∑ a, ∑ b, ccbGA a b v * ∑ m, ccbGA k m v * ((v (Sum.inr (Sum.inl (a, b, m))) +
    v (Sum.inr (Sum.inl (b, a, m))) - v (Sum.inr (Sum.inl (m, a, b)))) / 2) +
    ∑ m, ccbGA k m v * v (Sum.inr (Sum.inr m))

/-- The coordinates are smooth. -/
theorem ccb_contDiffAt_coord {d : ℕ} (idx : CcbIdx d) (v : CcbIdx d → ℝ) :
    ContDiffAt ℝ ∞ (fun w : CcbIdx d → ℝ => w idx) v :=
  (contDiff_apply (𝕜 := ℝ) (E := ℝ) idx).contDiffAt

/-- `ccbGA` is smooth on `{det ≠ 0}`. -/
theorem ccb_contDiffAt_GA {d : ℕ} {v : CcbIdx d → ℝ} (hv : (ccbMat v).det ≠ 0) (k l : Fin d) :
    ContDiffAt ℝ ∞ (ccbGA k l) v :=
  ccps_contDiffAt_inv ccbMat (fun a b => ccb_contDiffAt_coord (Sum.inl (a, b)) v) hv k l

/-- `ccbGB` is smooth on `{det ≠ 0}`. -/
theorem ccb_contDiffAt_GB {d : ℕ} {v : CcbIdx d → ℝ} (hv : (ccbMat v).det ≠ 0) (k : Fin d) :
    ContDiffAt ℝ ∞ (ccbGB k) v := by
  have hA := ccb_contDiffAt_GA hv
  have hc := fun idx : CcbIdx d => ccb_contDiffAt_coord idx v
  unfold ccbGB
  refine ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hA a b).mul
    (ContDiffAt.sum fun m _ => (hA k m).mul ?_)).neg).add
    (ContDiffAt.sum fun m _ => (hA k m).mul (hc _))
  exact (((hc _).add (hc _)).sub (hc _)).div_const 2

section Jet

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ℝ} {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The jet `Jᵢ(x) = (Gᵢ, ∂Gᵢ, τᵢ)(x)` of the moving chart. -/
def ccbJet (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) : CcbIdx c.dim → ℝ :=
  Sum.elim (fun p => ccpMetric Z φ ψ c ch i x p.1 p.2)
    (Sum.elim (fun q => ccpMetricDeriv Z φ ψ c ch i x q.1 q.2.1 q.2.2)
      (fun m => ccpTime Z φ ψ c ch i x m))

end Jet

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (a2-iii-3c), proved.** See the module docstring. -/
theorem centredChartCoordCoeffAlgebra : CentredChartCoordCoeffAlgebraStatement.{u} E := by
  intro Y I F Z φ ψ c ch K hsm hbd hL r
  classical
  obtain ⟨L, hLc, hLdet, hLev⟩ := hL
  -- smoothness of the jet
  have hJs : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (ccbJet Z φ ψ c ch i) x := by
    filter_upwards [hsm] with i hi x hx
    obtain ⟨hG, hτ⟩ := hi x hx
    refine contDiffAt_pi.2 fun idx => ?_
    rcases idx with p | q | m
    · exact hG p.1 p.2
    · exact ((hG q.2.1 q.2.2).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((EuclideanSpace.single q.1 (1 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin c.dim) × ℝ)))
    · exact hτ m
  -- bounds on the derivatives of the jet
  have hJb : ∀ j : ℕ, ∃ Cj : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (ccbJet Z φ ψ c ch i) x‖ ≤ Cj := by
    intro j
    obtain ⟨C1, h1⟩ := hbd j
    obtain ⟨C2, h2⟩ := hbd (j + 1)
    refine ⟨|C1| + |C2|, ?_⟩
    filter_upwards [h1, h2, hsm, hJs] with i hi1 hi2 his hiJ x hx
    refine ccb_norm_iteratedFDeriv_pi_le ((hiJ x hx).of_le (ccb_nat_le_infty j))
      (by positivity) fun idx => ?_
    rcases idx with p | q | m
    · exact ((hi1 x hx).1 p.1 p.2).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · have hv : ‖((EuclideanSpace.single q.1 (1 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin c.dim) × ℝ)‖ ≤ 1 := by
        rw [Prod.norm_mk, PiLp.norm_single, norm_zero, norm_one]
        exact max_le le_rfl zero_le_one
      have hd := ccb_norm_iteratedFDeriv_fderiv_apply_le
        (((his x hx).1 q.2.1 q.2.2).of_le (by exact_mod_cast ccb_nat_le_infty (j + 1)))
        ((EuclideanSpace.single q.1 (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ)
      have h2' := (hi2 x hx).1 q.2.1 q.2.2
      calc ‖iteratedFDeriv ℝ j (fun y => ccbJet Z φ ψ c ch i y (Sum.inr (Sum.inl q))) x‖
          ≤ _ := hd
        _ ≤ 1 * |C2| := by
          refine mul_le_mul hv ?_ (norm_nonneg _) zero_le_one
          exact_mod_cast h2'.trans (le_abs_self _)
        _ ≤ |C1| + |C2| := by
          rw [one_mul]
          exact le_add_of_nonneg_left (abs_nonneg _)
    · exact ((hi1 x hx).2 m).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  choose Cj hCj using hJb
  have hev : ∀ᶠ i in atTop, ∀ j : Fin (r + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (ccbJet Z φ ψ c ch i) x‖ ≤ Cj j :=
    eventually_all.2 fun j => hCj j
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 + ∑ j : Fin (r + 1), |Cj j| := ⟨_, rfl⟩
  have hCD : ∀ j : Fin (r + 1), Cj j ≤ D := fun j => by
    rw [hDdef]
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j : Fin (r + 1) => |Cj j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  -- the compact set of jets
  have hMc : Continuous (ccbMat (d := c.dim)) :=
    continuous_matrix fun a b => continuous_apply (Sum.inl (a, b))
  have hU : IsOpen {v : CcbIdx c.dim → ℝ | (ccbMat v).det ≠ 0} :=
    isOpen_ne_fun hMc.matrix_det continuous_const
  have hLV : IsCompact (ccbMat ⁻¹' L ∩ Metric.closedBall (0 : CcbIdx c.dim → ℝ) D) :=
    (isCompact_closedBall 0 D).inter_left (hLc.isClosed.preimage hMc)
  have hLVU : ccbMat ⁻¹' L ∩ Metric.closedBall (0 : CcbIdx c.dim → ℝ) D ⊆
      {v : CcbIdx c.dim → ℝ | (ccbMat v).det ≠ 0} := fun v hv => hLdet _ hv.1
  choose CA hCA using fun k l : Fin c.dim =>
    ccb_comp_bound (X := EuclideanSpace ℝ (Fin c.dim) × ℝ) hU
      (fun v hv => (ccb_contDiffAt_GA hv k l).contDiffWithinAt) hLV hLVU r
  choose CB hCB using fun k : Fin c.dim =>
    ccb_comp_bound (X := EuclideanSpace ℝ (Fin c.dim) × ℝ) hU
      (fun v hv => (ccb_contDiffAt_GB hv k).contDiffWithinAt) hLV hLVU r
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = ∑ p : Fin c.dim × Fin c.dim, |CA p.1 p.2| + ∑ k, |CB k| := ⟨_, rfl⟩
  have hAS : ∀ k l, CA k l ≤ S := fun k l => by
    rw [hSdef]
    exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun p : Fin c.dim × Fin c.dim => |CA p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (k, l))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hBS : ∀ k, CB k ≤ S := fun k => by
    rw [hSdef]
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun k => |CB k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine ⟨r.factorial * S * D ^ r, ?_⟩
  filter_upwards [hJs, hev, hLev] with i hiJ hiD hiL x hx
  have hfx : ContDiffAt ℝ r (ccbJet Z φ ψ c ch i) x := (hiJ x hx).of_le (ccb_nat_le_infty r)
  have hmem : ccbJet Z φ ψ c ch i x ∈
      ccbMat ⁻¹' L ∩ Metric.closedBall (0 : CcbIdx c.dim → ℝ) D := by
    refine ⟨hiL x hx, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := hiD 0 x hx
    rw [Fin.val_zero, norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hCD 0)
  have hpow : ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j (ccbJet Z φ ψ c ch i) x‖ ≤ D ^ j := by
    intro j h1 h2
    have h := hiD ⟨j, Nat.lt_succ_of_le h2⟩ x hx
    exact h.trans ((hCD _).trans (le_self_pow₀ hD1 (by omega)))
  have hmono : ∀ C' : ℝ, C' ≤ S →
      (r.factorial : ℝ) * C' * D ^ r ≤ r.factorial * S * D ^ r := fun C' hC' =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (Nat.cast_nonneg _))
      (pow_nonneg hD0 r)
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rw [show ccpA Z φ ψ c ch i k l = ccbGA k l ∘ ccbJet Z φ ψ c ch i from rfl]
    exact (hCA k l D _ x hfx hmem hpow).trans (hmono _ (hAS k l))
  · rw [show ccpB Z φ ψ c ch i k = ccbGB k ∘ ccbJet Z φ ψ c ch i from rfl]
    exact (hCB k D _ x hfx hmem hpow).trans (hmono _ (hBS k))

end RicciFlow.Bamler.Structure
