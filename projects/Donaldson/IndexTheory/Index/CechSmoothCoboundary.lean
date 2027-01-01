import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linter

/-!
# S00, G3: smooth real Čech cocycles are coboundaries

Let `U : ι → Set M` be a finite family of open sets and `φ` a smooth partition of unity on `M`
subordinate to `U`. Ordered Čech cochains with smooth real values are families of functions
`M → ℝ`, each smooth on the corresponding intersection.

* `exists_coboundary_one`: a degree-one cocycle `θ` (`θ j k − θ i k + θ i j = 0` on `U i ∩ U j ∩ U k`)
  is a coboundary, `θ i j = η j − η i` on `U i ∩ U j`, with `η i` smooth on `U i`.
* `exists_coboundary_two`: a degree-two cocycle `θ` (`θ j k l − θ i k l + θ i j l − θ i j k = 0` on
  the quadruple intersections) is a coboundary, `θ i j k = η j k − η i k + η i j` on the triple
  intersections, with `η i j` smooth on `U i ∩ U j`.

Both use the partition-of-unity homotopy `η = Σ_l φ_l θ_l…`.
-/
noncomputable section
namespace IndexTheory.Index.CechSmoothCoboundary
open Set Filter Function
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A cutoff times a function smooth on the cutoff's open support set is smooth on any open set
`S`, provided the function is smooth on `S ∩ U` and the cutoff is supported in `U`. -/
theorem contMDiffOn_smul_of_tsupport {U S : Set M} (hU : IsOpen U) (hS : IsOpen S)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφU : tsupport φ ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (U ∩ S)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => φ x * f x) S := by
  intro x hx
  by_cases hxφ : x ∈ tsupport φ
  · have hxUS : x ∈ U ∩ S := ⟨hφU hxφ, hx⟩
    have hat : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => φ x * f x) x :=
      (hφ x).mul (hf.contMDiffAt ((hU.inter hS).mem_nhds hxUS))
    exact hat.contMDiffWithinAt
  · have h0 : (fun x => φ x * f x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have := notMem_tsupport_iff_eventuallyEq.mp hxφ
      filter_upwards [this] with y hy
      simp [hy]
    exact (contMDiffAt_const.congr_of_eventuallyEq h0).contMDiffWithinAt

/-- The partition values sum to one, as a finite sum. -/
theorem sum_partition_eq_one {s : Set M} (φ : SmoothPartitionOfUnity ι I M s) {x : M}
    (hx : x ∈ s) : ∑ l, φ l x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact φ.sum_eq_one hx

/-- **G3, degree one.** A smooth real Čech 1-cocycle on a finite open cover with a subordinate
smooth partition of unity is a coboundary. -/
theorem exists_coboundary_one (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (φ : SmoothPartitionOfUnity ι I M univ) (hφ : φ.IsSubordinate U)
    (θ : ι → ι → M → ℝ) (hθ : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (θ i j) (U i ∩ U j))
    (hcoc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ j k x - θ i k x + θ i j x = 0) :
    ∃ η : ι → M → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) (U i)) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = η j x - η i x := by
  refine ⟨fun i x => ∑ l, φ l x * θ l i x, fun i => ?_, fun i j x hx => ?_⟩
  · have hsum : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ l, φ l x * θ l i x) (U i) := by
      exact contMDiffOn_finsetSum (t := (Finset.univ : Finset ι)) (fun l _ =>
          contMDiffOn_smul_of_tsupport (hU l) (hU i) (φ l).contMDiff (hφ l) (hθ l i))
    exact hsum
  · change θ i j x = ∑ l, φ l x * θ l j x - ∑ l, φ l x * θ l i x
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ l, φ l x * θ l j x - φ l x * θ l i x = φ l x * θ i j x := by
      intro l
      by_cases hl : φ l x = 0
      · simp [hl]
      · have hxl : x ∈ U l := hφ l (subset_tsupport _ hl)
        have h := hcoc l i j x ⟨⟨hxl, hx.1⟩, hx.2⟩
        rw [← mul_sub]
        congr 1
        linarith
    rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.sum_mul,
      sum_partition_eq_one φ (mem_univ x), one_mul]

/-- **G3, degree two.** A smooth real Čech 2-cocycle on a finite open cover with a subordinate
smooth partition of unity is a coboundary. -/
theorem exists_coboundary_two (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (φ : SmoothPartitionOfUnity ι I M univ) (hφ : φ.IsSubordinate U)
    (θ : ι → ι → ι → M → ℝ)
    (hθ : ∀ i j k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (θ i j k) (U i ∩ U j ∩ U k))
    (hcoc : ∀ i j k l, ∀ x ∈ U i ∩ U j ∩ U k ∩ U l,
      θ j k l x - θ i k l x + θ i j l x - θ i j k x = 0) :
    ∃ η : ι → ι → M → ℝ, (∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i j) (U i ∩ U j)) ∧
      ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i j k x = η j k x - η i k x + η i j x := by
  refine ⟨fun i j x => ∑ l, φ l x * θ l i j x, fun i j => ?_, fun i j k x hx => ?_⟩
  · have hsum : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ l, φ l x * θ l i j x) (U i ∩ U j) := by
      exact contMDiffOn_finsetSum (t := (Finset.univ : Finset ι)) (fun l _ =>
          contMDiffOn_smul_of_tsupport (hU l) ((hU i).inter (hU j)) (φ l).contMDiff (hφ l)
            ((hθ l i j).mono (fun y hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)))
    exact hsum
  · change θ i j k x = ∑ l, φ l x * θ l j k x - ∑ l, φ l x * θ l i k x + ∑ l, φ l x * θ l i j x
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ l, φ l x * θ l j k x - φ l x * θ l i k x + φ l x * θ l i j x =
        φ l x * θ i j k x := by
      intro l
      by_cases hl : φ l x = 0
      · simp [hl]
      · have hxl : x ∈ U l := hφ l (subset_tsupport _ hl)
        have h := hcoc l i j k x ⟨⟨⟨hxl, hx.1.1⟩, hx.1.2⟩, hx.2⟩
        rw [← mul_sub, ← mul_add]
        congr 1
        linarith
    rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.sum_mul,
      sum_partition_eq_one φ (mem_univ x), one_mul]

end IndexTheory.Index.CechSmoothCoboundary
#lint- only unusedArguments simpNF checkType synTaut
