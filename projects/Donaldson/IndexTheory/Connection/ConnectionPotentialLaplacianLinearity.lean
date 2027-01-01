import IndexTheory.Connection.ConnectionPotentialLaplacianParameter
import IndexTheory.Connection.ConnectionLaplacianLinearity

/-! # Scalar linearity of iterated connection Laplacians with potential -/
noncomputable section
open Bundle CovariantDerivative Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private theorem potential_iterate_smooth_on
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

/-- Constant scalars commute with every finite power of the connection Laplacian
minus a smooth potential, using only smoothness on the open evaluation domain. -/
theorem iterate_rawBundleConnLap_sub_const_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (a : ℝ) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q := by
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  have hs (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) σ)) U :=
    potential_iterate_smooth_on g cov hc K hK hU hσ j
  have has (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) (a • σ))) U :=
    potential_iterate_smooth_on g cov hc K hK hU
      ((contMDiffOn_const (c := a)).smul_section hσ) j
  change ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) (a • σ)) y = (a • ((L^[j]) σ)) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((has j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) (a • σ)) q - K q (((L^[j]) (a • σ)) q) = _
    rw [hlap, ih hq, rawBundleConnLap_const_smul_at g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))]
    simp only [map_smul, L, smul_sub]

end DifferentialGeometry.Geometry.Connection
