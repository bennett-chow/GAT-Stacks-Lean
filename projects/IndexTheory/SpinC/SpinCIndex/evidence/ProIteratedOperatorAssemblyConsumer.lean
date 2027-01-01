import IndexTheory.Connection.ConnectionPotentialLaplacianLinearity
import IndexTheory.Connection.ConnectionLaplacianLinearity

/-! # Scalar linearity of iterated connection Laplacians with potential -/
noncomputable section
open Bundle CovariantDerivative Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection
namespace IndexTheory.SpinCIndex.ProIteratedOperatorAssemblyConsumer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Spatial smoothness of every finite actual potential-Laplacian iterate. -/
theorem potential_iterate_smooth_on
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) (j : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ)) U := by
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.2⟩ : TotalSpace F V)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := 𝓘(ℝ, ℝ))
    g cov hc K hK (isOpen_univ.prod hU) (σ := fun _ => σ) hp j
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)


/-- Additivity of every finite iterate on a common open smoothness domain. -/
theorem iterate_potential_operator_add
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U)
    {σ τ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) U)
    (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    ((L^[j]) (σ + τ)) q = ((L^[j]) σ) q + ((L^[j]) τ) q := by
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  have hs j := potential_iterate_smooth_on g cov hc K hK hU hσ j
  have ht j := potential_iterate_smooth_on g cov hc K hK hU hτ j
  have hsum j := potential_iterate_smooth_on g cov hc K hK hU (hσ.add_section hτ) j
  change ((L^[j]) (σ + τ)) q = ((L^[j]) σ) q + ((L^[j]) τ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) (σ + τ)) y = (((L^[j]) σ) + ((L^[j]) τ)) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hsum j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) (σ + τ)) q - K q (((L^[j]) (σ + τ)) q) = _
    rw [hlap, ih hq, rawBundleConnLap_add_at g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((ht j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))]
    simp only [map_add, L]
    abel

/-- Finite summation commutes with every finite actual potential-Laplacian
iterate, under local smoothness of precisely the summands on one open set. -/
theorem iterate_potential_operator_finset_sum
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U)
    {J : Type*} (s : Finset J) (σ : J → ∀ x, V x)
    (hσ : ∀ k ∈ s, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (σ k)) U)
    (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun v x => rawBundleConnLap g cov v x - K x (v x)
    ((L^[j]) (fun y => ∑ k ∈ s, σ k y)) q = ∑ k ∈ s, ((L^[j]) (σ k)) q := by
  let L := fun v x => rawBundleConnLap g cov v x - K x (v x)
  have hbase : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun y => ∑ k ∈ s, σ k y)) U :=
    ContMDiffOn.sum_section hσ
  have hs k hk j := potential_iterate_smooth_on g cov hc K hK hU (hσ k hk) j
  have hsum j := potential_iterate_smooth_on g cov hc K hK hU hbase j
  change ((L^[j]) (fun y => ∑ k ∈ s, σ k y)) q = ∑ k ∈ s, ((L^[j]) (σ k)) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) (fun x => ∑ k ∈ s, σ k x)) y =
        (fun x => ∑ k ∈ s, ((L^[j]) (σ k)) x) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hsum j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) (fun x => ∑ k ∈ s, σ k x)) q -
      K q (((L^[j]) (fun x => ∑ k ∈ s, σ k x)) q) = _
    rw [hlap, ih hq, rawBundleConnLap_finset_sum_at g cov hc s
      (fun k => (L^[j]) (σ k))
      (fun k hk => (((hs k hk j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)))]
    simp only [map_sum, L, Finset.sum_sub_distrib]

/-- Constant weighted finite summation for all raw spatial powers. -/
theorem iterate_potential_operator_weighted_sum
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U)
    {J : Type*} (s : Finset J) (σ : J → ∀ x, V x)
    (hσ : ∀ k ∈ s, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (σ k)) U)
    (w : J → ℝ) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun v x => rawBundleConnLap g cov v x - K x (v x)
    ((L^[j]) (fun y => ∑ k ∈ s, w k • σ k y)) q =
      ∑ k ∈ s, w k • ((L^[j]) (σ k)) q := by
  dsimp only
  rw [iterate_potential_operator_finset_sum g cov hc K hK hU s
    (fun k y => w k • σ k y)
    (fun k hk => (contMDiffOn_const (c := w k)).smul_section (hσ k hk)) j hq]
  apply Finset.sum_congr rfl
  intro k hk
  exact iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU (hσ k hk) (w k) j hq

#check @potential_iterate_smooth_on
#print axioms potential_iterate_smooth_on
#check @iterate_potential_operator_add
#print axioms iterate_potential_operator_add
#check @iterate_potential_operator_finset_sum
#print axioms iterate_potential_operator_finset_sum
#check @iterate_potential_operator_weighted_sum
#print axioms iterate_potential_operator_weighted_sum
end IndexTheory.SpinCIndex.ProIteratedOperatorAssemblyConsumer
