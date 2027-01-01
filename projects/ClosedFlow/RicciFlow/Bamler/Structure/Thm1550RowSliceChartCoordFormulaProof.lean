/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffSmoothProof

/-! # Theorem 15.50 (iv): coordinate formulas and their uniform convergence (child (c))

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

The coordinate expressions used by the chart-local children of
`Thm1550RowSliceChartLocalChildren.lean`, on `ℝᵈ = EuclideanSpace ℝ (Fin d)`:

* `rsclD1 f z a = ∂_a f(z)`, `rsclD2 f z a b = ∂_a ∂_b f(z)` and, for a matrix field `G`,
  `rsclDG G z m a b = ∂_m G_ab(z)`;
* the gradient pairing `rsclGrad G α β = G^{ab} α_a β_b` (`G^{ab}` the inverse matrix);
* the Voss–Weyl (non-divergence) Laplacian
  `rsclLap G ∂G β H = G^{ab} (H_ab - Γ^m_ab β_m)`, with
  `Γ^m_ab = ½ G^{mn} (∂_a G_bn + ∂_b G_an - ∂_n G_ab)`.

Both formulas are smooth, hence continuous, on `{det G ≠ 0}` (`rscl_continuousOn_grad`,
`rscl_continuousOn_lap`, from `ccps_contDiffAt_inv`). The generic analysis child (c) is
`rscl_eventually_abs_sub_le`: a map continuous on an open set `U` of a proper space, composed
with data converging uniformly on a compact `K` to a limit continuous on `K` with values in `U`,
converges uniformly (a closed thickening of the compact limit image stays in `U`, where the map
is uniformly continuous).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace RicciFlow.Bamler.Structure

/-! ## Coordinate expressions -/

section Formulas

variable {d : ℕ}

/-- The standard basis vector `e_a` of `ℝᵈ`. -/
def rsclE (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single a (1 : ℝ)

/-- The coordinate differential `∂_a f(z)`. -/
def rsclD1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun a => fderiv ℝ f z (rsclE a)

/-- The coordinate second derivatives `∂_a ∂_b f(z)`. -/
def rsclD2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin d → ℝ :=
  fun a b => fderiv ℝ (fun z' => fderiv ℝ f z' (rsclE b)) z (rsclE a)

/-- The coordinate derivatives `∂_m G_ab(z)` of a matrix field. -/
def rsclDG (G : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin d → Fin d → ℝ :=
  fun m a b => fderiv ℝ (fun z' => G z' a b) z (rsclE m)

/-- The coordinate gradient pairing `G^{ab} α_a β_b`. -/
def rsclGrad (G : Fin d → Fin d → ℝ) (α β : Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, (Matrix.of G)⁻¹ a b * α a * β b

/-- The Christoffel symbols `Γ^m_ab = ½ G^{mn} (∂_a G_bn + ∂_b G_an - ∂_n G_ab)`, with
`DG m a b = ∂_m G_ab`. -/
def rsclChristoffel (G : Fin d → Fin d → ℝ) (DG : Fin d → Fin d → Fin d → ℝ) (m a b : Fin d) :
    ℝ :=
  ∑ n, (Matrix.of G)⁻¹ m n * ((DG a b n + DG b a n - DG n a b) / 2)

/-- The coordinate Laplacian `G^{ab} (H_ab - Γ^m_ab β_m)`. -/
def rsclLap (G : Fin d → Fin d → ℝ) (DG : Fin d → Fin d → Fin d → ℝ) (β : Fin d → ℝ)
    (H : Fin d → Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, (Matrix.of G)⁻¹ a b * (H a b - ∑ m, rsclChristoffel G DG m a b * β m)

end Formulas

/-! ## Continuity on `{det G ≠ 0}` -/

section Continuity

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The entries of the inverse of a smooth matrix field are smooth where it is invertible. -/
theorem rscl_contDiffAt_inv {G : X → Fin d → Fin d → ℝ} {x : X}
    (hG : ContDiff ℝ ∞ G) (hx : (Matrix.of (G x)).det ≠ 0) (a b : Fin d) :
    ContDiffAt ℝ ∞ (fun y => (Matrix.of (G y))⁻¹ a b) x :=
  ccps_contDiffAt_inv (fun y => Matrix.of (G y))
    (fun a' b' => ((contDiff_pi.1 (contDiff_pi.1 hG a') b')).contDiffAt) hx a b

/-- The pairing `rsclGrad` is continuous on `{det G ≠ 0}`. -/
theorem rscl_continuousOn_grad :
    ContinuousOn (fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      rsclGrad p.1 p.2.1 p.2.2) {p | (Matrix.of p.1).det ≠ 0} := by
  intro p hp
  have hA := rscl_contDiffAt_inv (G := fun q : (Fin d → Fin d → ℝ) × (Fin d → ℝ) ×
    (Fin d → ℝ) => q.1) contDiff_fst hp
  have hα : ∀ a : Fin d, ContDiffAt ℝ ∞
      (fun q : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.1 a) p := fun a =>
    ((contDiff_pi.1 (contDiff_fst.comp contDiff_snd)) a).contDiffAt
  have hβ : ∀ b : Fin d, ContDiffAt ℝ ∞
      (fun q : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => q.2.2 b) p := fun b =>
    ((contDiff_pi.1 (contDiff_snd.comp contDiff_snd)) b).contDiffAt
  have h : ContDiffAt ℝ ∞ (fun q : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      rsclGrad q.1 q.2.1 q.2.2) p := by
    unfold rsclGrad
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ((hA a b).mul (hα a)).mul (hβ b)
  exact h.continuousAt.continuousWithinAt

/-- The Laplacian formula `rsclLap` is continuous on `{det G ≠ 0}`. -/
theorem rscl_continuousOn_lap :
    ContinuousOn (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) => rsclLap p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | (Matrix.of p.1).det ≠ 0} := by
  intro p hp
  have hA := rscl_contDiffAt_inv (G := fun q : (Fin d → Fin d → ℝ) ×
    (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1) contDiff_fst hp
  have hDG : ∀ m a b : Fin d, ContDiffAt ℝ ∞ (fun q : (Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.2.1 m a b) p :=
    fun m a b => (contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1
      (contDiff_fst.comp contDiff_snd) m) a) b).contDiffAt
  have hβ : ∀ m : Fin d, ContDiffAt ℝ ∞ (fun q : (Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.2.2.1 m) p :=
    fun m => (contDiff_pi.1 (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) m).contDiffAt
  have hH : ∀ a b : Fin d, ContDiffAt ℝ ∞ (fun q : (Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.2.2.2 a b) p :=
    fun a b => (contDiff_pi.1 (contDiff_pi.1
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) a) b).contDiffAt
  have h : ContDiffAt ℝ ∞ (fun q : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → ℝ) × (Fin d → Fin d → ℝ) => rsclLap q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
    unfold rsclLap rsclChristoffel
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hA a b).mul ((hH a b).sub
      (ContDiffAt.sum fun m _ => (ContDiffAt.sum fun n _ => (hA m n).mul ?_).mul (hβ m)))
    exact (((hDG a b n).add (hDG b a n)).sub (hDG n a b)).div_const 2
  exact h.continuousAt.continuousWithinAt

end Continuity

/-! ## Child (c): uniform convergence of a continuous formula -/

/-- **Child (c), proved.** If `Φ` is continuous on an open set `U` of a proper metric space,
`F_j → F` uniformly on a compact `K`, and `F` is continuous on `K` with values in `U`, then
`Φ ∘ F_j → Φ ∘ F` uniformly on `K`. -/
theorem rscl_eventually_abs_sub_le {X P : Type*} [TopologicalSpace X] [PseudoMetricSpace P]
    [ProperSpace P] {U : Set P} (hU : IsOpen U) {Φ : P → ℝ} (hΦ : ContinuousOn Φ U)
    {K : Set X} (hK : IsCompact K) {F : ℕ → X → P} {F₀ : X → P} (hF₀ : ContinuousOn F₀ K)
    (hF₀U : MapsTo F₀ K U) (hconv : TendstoUniformlyOn F F₀ atTop K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, |Φ (F j x) - Φ (F₀ x)| ≤ ε := by
  have hL : IsCompact (F₀ '' K) := hK.image_of_continuousOn hF₀
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU (image_subset_iff.2 hF₀U)
  have huc : UniformContinuousOn Φ (Metric.cthickening δ (F₀ '' K)) :=
    hL.cthickening.uniformContinuousOn_of_continuous (hΦ.mono hδU)
  obtain ⟨η, hη, hηΦ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv (min δ η) (lt_min hδ hη)] with j hj x hx
  have hd : dist (F₀ x) (F j x) < min δ η := hj x hx
  have h1 : F₀ x ∈ Metric.cthickening δ (F₀ '' K) :=
    Metric.self_subset_cthickening _ (mem_image_of_mem F₀ hx)
  have h2 : F j x ∈ Metric.cthickening δ (F₀ '' K) :=
    Metric.mem_cthickening_of_dist_le (F j x) (F₀ x) δ _ (mem_image_of_mem F₀ hx)
      (by rw [dist_comm]; exact (hd.trans_le (min_le_left _ _)).le)
  have h3 := hηΦ (F j x) h2 (F₀ x) h1 (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h3
  exact h3.le

/-- Uniform convergence of a pair from that of its components. -/
theorem rscl_tendstoUniformlyOn_prodMk {X P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {K : Set X} {F : ℕ → X → P} {F₀ : X → P} {H : ℕ → X → Q}
    {H₀ : X → Q} (hF : TendstoUniformlyOn F F₀ atTop K) (hH : TendstoUniformlyOn H H₀ atTop K) :
    TendstoUniformlyOn (fun j x => (F j x, H j x)) (fun x => (F₀ x, H₀ x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hH ⊢
  intro ε hε
  filter_upwards [hF ε hε, hH ε hε] with j hj hj' x hx
  rw [Prod.dist_eq]
  exact max_lt (hj x hx) (hj' x hx)

/-- A constant sequence converges uniformly. -/
theorem rscl_tendstoUniformlyOn_const {X P : Type*} [PseudoMetricSpace P] (K : Set X)
    (f : X → P) : TendstoUniformlyOn (fun _ : ℕ => f) f atTop K :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

/-- **Child (c), vanishing limit.** As `rscl_eventually_abs_sub_le`, when `Φ ∘ F = 0` on `K`. -/
theorem rscl_eventually_abs_le_of_eq_zero {X P : Type*} [TopologicalSpace X]
    [PseudoMetricSpace P] [ProperSpace P] {U : Set P} (hU : IsOpen U) {Φ : P → ℝ}
    (hΦ : ContinuousOn Φ U) {K : Set X} (hK : IsCompact K) {F : ℕ → X → P} {F₀ : X → P}
    (hF₀ : ContinuousOn F₀ K) (hF₀U : MapsTo F₀ K U) (hconv : TendstoUniformlyOn F F₀ atTop K)
    (hzero : ∀ x ∈ K, Φ (F₀ x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, |Φ (F j x)| ≤ ε := by
  filter_upwards [rscl_eventually_abs_sub_le hU hΦ hK hF₀ hF₀U hconv hε] with j hj x hx
  have h := hj x hx
  rwa [hzero x hx, sub_zero] at h

/-- The invertible coefficient matrices form an open set. -/
theorem rscl_isOpen_det_ne {d : ℕ} {Q : Type*} [TopologicalSpace Q] :
    IsOpen {p : (Fin d → Fin d → ℝ) × Q | (Matrix.of p.1).det ≠ 0} :=
  isOpen_ne_fun (continuous_matrix (f := fun p : (Fin d → Fin d → ℝ) × Q => Matrix.of p.1)
    fun a b => (continuous_apply_apply a b).comp continuous_fst).matrix_det continuous_const

/-- A compact chart ball around a chart point and an open neighbourhood mapped into it. -/
theorem rscl_exists_chart_nbhd {X : Type*} [TopologicalSpace X] {d : ℕ}
    (c' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d))) {q₀ : X} (hq₀ : q₀ ∈ c'.source) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ c'.target ∧
      ∃ O : Set X, IsOpen O ∧ q₀ ∈ O ∧ O ⊆ c'.source ∧ ∀ q ∈ O, c' q ∈ K := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 c'.open_target (c' q₀) (c'.map_source hq₀)
  exact ⟨Metric.closedBall (c' q₀) (ρ / 2), isCompact_closedBall _ _,
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball,
    c'.source ∩ c' ⁻¹' Metric.ball (c' q₀) (ρ / 2),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨hq₀, Metric.mem_ball_self (half_pos hρ)⟩, inter_subset_left,
    fun q hq => Metric.ball_subset_closedBall hq.2⟩

end RicciFlow.Bamler.Structure
