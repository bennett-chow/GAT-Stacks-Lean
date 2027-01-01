import RicciFlow.VolumeDichotomy.SectionalEvolutionHodgeConvergence
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import Mathlib.Topology.MetricSpace.Sequences

/-! Compactness of actual orthonormal frames for converging positive metric forms.
The prescribed first vector may be a converging potential normal. No convergence
of the remaining frame vectors is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {V : Type*} [oldNorm : NormedAddCommGroup V] [oldSpace : NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Unit vectors for converging positive forms eventually lie in one compact
ellipsoid of the limit form. The bound is obtained by compactness of its unit sphere. -/
theorem eventually_unit_vectors_in_limit_ellipsoid
    (D : MetricFiberData V) (q : ℕ → V →L[ℝ] V →L[ℝ] ℝ)
    (hq : Tendsto q atTop (𝓝 D.innerCLM)) :
    ∀ᶠ n in atTop, ∀ v : V, q n v v = 1 → D.inner v v ≤ 2 := by
  let U : Set V := {v | D.inner v v = 1}
  have hU : IsCompact U :=
    (D.isCompact_inner_self_le 1).of_isClosed_subset
      (isClosed_eq (D.continuous_inner.comp (continuous_id.prodMk continuous_id)) continuous_const)
      (fun _ hv => hv.le)
  have hc : Continuous (fun p : (V →L[ℝ] V →L[ℝ] ℝ) × V => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have he : ∀ᶠ Q in 𝓝 D.innerCLM, ∀ u ∈ U, |Q u u - 1| < (1 / 2 : ℝ) :=
    hU.eventually_forall_of_forall_eventually fun u hu => by
      have hu' : D.inner u u = 1 := hu
      apply ((hc.sub continuous_const).abs.continuousAt).eventually_lt_const
      simpa only [Pi.sub_apply, MetricFiberData.innerCLM_apply, hu', sub_self, abs_zero] using
        (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hq.eventually he] with n hn v hv
  by_cases hz : v = 0
  · subst v
    simp only [map_zero] at hv
    norm_num at hv
  let r := Real.sqrt (D.inner v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (D.inner_pos_of_ne_zero hz)
  have hr2 : r ^ 2 = D.inner v v := Real.sq_sqrt (D.inner_nonneg v)
  have hu : r⁻¹ • v ∈ U := by
    change D.innerCLM (r⁻¹ • v) (r⁻¹ • v) = 1
    simp only [map_smul, smul_apply, smul_eq_mul,
      MetricFiberData.innerCLM_apply]
    rw [← hr2]
    field_simp
  have hh := (abs_lt.mp (hn _ hu)).1
  have hqv : q n (r⁻¹ • v) (r⁻¹ • v) = (r ^ 2)⁻¹ := by
    simp only [map_smul, smul_apply, smul_eq_mul, hv]
    ring
  rw [hqv] at hh
  have hrr : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmul := mul_lt_mul_of_pos_right hh hrr
  rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hrr), one_mul] at hmul
  nlinarith

/-- A common subsequence of all vectors of an orthonormal frame converges.
Its limit is orthonormal for the limiting metric, including repeated spectral
situations. A prescribed convergent first vector is retained exactly. -/
theorem exists_orthonormal_frame_subsequence
    {r : ℕ} (D : MetricFiberData V) (q : ℕ → V →L[ℝ] V →L[ℝ] ℝ)
    (hq : Tendsto q atTop (𝓝 D.innerCLM))
    (b : ℕ → Fin r → V)
    (hb : ∀ n i j, q n (b n i) (b n j) = if i = j then 1 else 0) :
    ∃ b₀ : Fin r → V, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (b ∘ k) atTop (𝓝 b₀) ∧
      ∀ i j, D.inner (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
  let K : Set (Fin r → V) := Set.pi univ (fun _ => {v | D.inner v v ≤ 2})
  have hK : IsCompact K := isCompact_univ_pi (fun _ => D.isCompact_inner_self_le 2)
  have hbK : ∀ᶠ n in atTop, b n ∈ K := by
    filter_upwards [eventually_unit_vectors_in_limit_ellipsoid D q hq] with n hn
    exact fun i _ => hn (b n i) (by simpa only [ite_true] using hb n i i)
  obtain ⟨b₀, _, k, hk, hbk⟩ := hK.isSeqCompact.subseq_of_frequently_in hbK.frequently
  refine ⟨b₀, k, hk, hbk, ?_⟩
  intro i j
  have hi := (tendsto_pi_nhds.mp hbk) i
  have hj := (tendsto_pi_nhds.mp hbk) j
  have heval : Continuous (fun p : ((V →L[ℝ] V →L[ℝ] ℝ) × V) × V =>
      p.1.1 p.1.2 p.2) :=
    ((continuous_fst.fst.clm_apply continuous_fst.snd).clm_apply continuous_snd)
  have hlim := heval.continuousAt.tendsto.comp
    (((hq.comp hk.tendsto_atTop).prodMk_nhds hi).prodMk_nhds hj)
  have heq : (fun n => q (k n) (b (k n) i) (b (k n) j)) =
      fun _ => if i = j then (1 : ℝ) else 0 := by
    funext n
    exact hb _ _ _
  change Tendsto (fun n => q (k n) (b (k n) i) (b (k n) j)) atTop
    (𝓝 (D.inner (b₀ i) (b₀ j))) at hlim
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Compactness retains an externally prescribed convergent normal. -/
theorem exists_orthonormal_frame_subsequence_with_normal
    (D : MetricFiberData V) (q : ℕ → V →L[ℝ] V →L[ℝ] ℝ)
    (hq : Tendsto q atTop (𝓝 D.innerCLM))
    (b : ℕ → Fin 4 → V)
    (hb : ∀ n i j, q n (b n i) (b n j) = if i = j then 1 else 0)
    (v : ℕ → V) (v₀ : V) (hv : Tendsto v atTop (𝓝 v₀))
    (hfirst : ∀ n, b n 0 = v n) :
    ∃ b₀ : Fin 4 → V, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (b ∘ k) atTop (𝓝 b₀) ∧ b₀ 0 = v₀ ∧
      ∀ i j, D.inner (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
  obtain ⟨b₀, k, hk, hbk, hb₀⟩ := exists_orthonormal_frame_subsequence D q hq b hb
  refine ⟨b₀, k, hk, hbk, ?_, hb₀⟩
  have hzero := (tendsto_pi_nhds.mp hbk) 0
  have heq : (fun n => (b ∘ k) n 0) = v ∘ k := funext (fun n => hfirst (k n))
  rw [heq] at hzero
  exact tendsto_nhds_unique hzero (hv.comp hk.tendsto_atTop)

/-- Matrix coefficients in one fixed basis determine convergence of the actual
continuous bilinear forms. -/
theorem bilinear_tendsto_of_basis_coefficients
    {ι : Type*} [Finite ι] (B : Module.Basis ι ℝ V)
    (q : ℕ → V →L[ℝ] V →L[ℝ] ℝ) (q₀ : V →L[ℝ] V →L[ℝ] ℝ)
    (hq : ∀ i j, Tendsto (fun n => q n (B i) (B j)) atTop (𝓝 (q₀ (B i) (B j)))) :
    Tendsto q atTop (𝓝 q₀) := by
  classical
  let _ := Fintype.ofFinite ι
  let L (i j : ι) : V →L[ℝ] V →L[ℝ] ℝ :=
    ((B.coord i).smulRight (B.coord j).toContinuousLinearMap).toContinuousLinearMap
  have hexpand (Q : V →L[ℝ] V →L[ℝ] ℝ) : Q = ∑ i, ∑ j, Q (B i) (B j) • L i j := by
    ext v w
    conv_lhs => rw [← B.sum_repr v, ← B.sum_repr w]
    simp only [map_sum, map_smul, smul_apply, sum_apply, smul_eq_mul,
      LinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, L]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (B.repr w) j * ((B.repr v) i * Q (B i) (B j)) =
      Q (B i) (B j) * ((B.repr v) i * (B.repr w) j)
    ring
  let _ : IsTopologicalAddGroup (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.isTopologicalAddGroup
  let htop : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.isTopologicalAddGroup
  let _ : ContinuousAdd (V →L[ℝ] V →L[ℝ] ℝ) := htop.toContinuousAdd
  have hh : Tendsto (fun n => ∑ i, ∑ j, q n (B i) (B j) • L i j) atTop
      (𝓝 (∑ i, ∑ j, q₀ (B i) (B j) • L i j)) :=
    tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) =>
      (hq i j).smul_const (L i j)))
  simpa only [← hexpand] using hh

/-- A positive metric form admits an actual full orthonormal basis starting
with any prescribed unit vector. -/
theorem exists_metric_basis_with_first (D : MetricFiberData V)
    (hdim : Module.finrank ℝ V = 4) (v : V) (hv : D.inner v v = 1) :
    ∃ B : Module.Basis (Fin 4) ℝ V, B 0 = v ∧
      ∀ i j, D.inner (B i) (B j) = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup V := D.toNormedAddCommGroupOfTopology
  let _ : InnerProductSpace ℝ V :=
    @MetricFiberData.toInnerProductSpaceOfTopology V oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let _ : SeminormedAddCommGroup V := oldNorm.toSeminormedAddCommGroup
              let _ : NormedSpace ℝ V := oldSpace
              infer_instance) _ _ D
  have ho : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp only [hij, ite_true, Set.domRestrict_apply]
    change D.inner v v = 1
    exact hv
  obtain ⟨B, hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simpa only [Fintype.card_fin] using hdim)
  refine ⟨B.toBasis, hB 0 (by simp only [mem_singleton_iff]), ?_⟩
  intro i j
  exact B.inner_eq_ite i j

/-- Construct full metric-orthonormal completions of the given normals and
extract a convergent subsequence, with no prescribed horizontal frame jets. -/
theorem exists_metric_frame_sequence_with_normal
    (D : ℕ → MetricFiberData V) (D₀ : MetricFiberData V)
    (hq : Tendsto (fun n => (D n).innerCLM) atTop (𝓝 D₀.innerCLM))
    (hdim : Module.finrank ℝ V = 4) (v : ℕ → V) (v₀ : V)
    (hvunit : ∀ n, (D n).inner (v n) (v n) = 1)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ b : ℕ → Module.Basis (Fin 4) ℝ V, ∃ b₀ : Fin 4 → V, ∃ k : ℕ → ℕ,
      (∀ n, b n 0 = v n) ∧
      (∀ n i j, (D n).inner (b n i) (b n j) = if i = j then 1 else 0) ∧
      StrictMono k ∧ Tendsto (fun n i => b (k n) i) atTop (𝓝 b₀) ∧
      b₀ 0 = v₀ ∧ ∀ i j, D₀.inner (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
  choose b hfirst hON using fun n => exists_metric_basis_with_first (D n) hdim (v n) (hvunit n)
  obtain ⟨b₀, k, hk, hbk, hzero, hb₀⟩ :=
    exists_orthonormal_frame_subsequence_with_normal D₀ (fun n => (D n).innerCLM) hq
      (fun n i => b n i) hON v v₀ hv hfirst
  exact ⟨b, b₀, k, hfirst, hON, hk, hbk, hzero, hb₀⟩

end RicciFlow.VolumeDichotomy
