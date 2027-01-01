import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Geometry.Manifold.BumpFunction

/-! Locality and smooth local regularity of the original Riemannian operators. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

section Gradient
variable [IsManifold I 1 M]

/-- The original gradient depends only on the scalar germ. -/
theorem mgradient_congr_of_eventuallyEq {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) : mgradient I f x = mgradient I g x := by
  have hd := h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  change mfderiv I 𝓘(ℝ, ℝ) f x = mfderiv I 𝓘(ℝ, ℝ) g x at hd
  unfold mgradient mvfderiv
  rw [hd, h.self_of_nhds]

end Gradient

section Laplacian
variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- The original Laplacian depends only on the scalar germ whenever its gradient
section is differentiable at the evaluation point. -/
theorem laplaceBeltrami_congr_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I I.tangent
      (fun y => (⟨y, mgradient I f y⟩ : TangentBundle I M)) x)
    (h : f =ᶠ[𝓝 x] g) : laplaceBeltrami I f x = laplaceBeltrami I g x := by
  have hgrad : ∀ᶠ y in 𝓝 x, mgradient I f y = mgradient I g y := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact mgradient_congr_of_eventuallyEq hy
  have htotal : (fun y => (⟨y, mgradient I f y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, mgradient I g y⟩ : TangentBundle I M)) := by
    filter_upwards [hgrad] with y hy
    exact congrArg (fun v => (⟨y, v⟩ : TangentBundle I M)) hy
  have hg := hf.congr_of_eventuallyEq htotal.symm
  have hc := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hf hg Filter.univ_mem hgrad
  unfold laplaceBeltrami divergence
  rw [hc]

end Laplacian

variable [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem smooth_extension_on {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨fun y => χ y * f y, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyU := hχ (tsupport_mul_subset_left hy)
    exact χ.contMDiffAt.mul ((hf y hyU).contMDiffAt (hU.mem_nhds hyU))
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_mul]

/-- A smooth scalar function on an open set has a smooth original gradient section
on that same set. -/
theorem contMDiffOn_mgradient {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, mgradient I f x⟩ : TangentBundle I M)) U := by
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  intro x hx
  obtain ⟨g, hg, heq⟩ := smooth_extension_on hU hf hx
  have hgrad : (fun y => (⟨y, mgradient I f y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, mgradient I g y⟩ : TangentBundle I M)) := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    exact congrArg (fun v => (⟨y, v⟩ : TangentBundle I M))
      (mgradient_congr_of_eventuallyEq hy.symm)
  have hg' : ContMDiff I I.tangent ∞
      (fun y => (⟨y, mgradient I g y⟩ : TangentBundle I M)) :=
    contMDiff_mgradient (n := ∞) (by simpa using hg)
  exact (hg'.contMDiffAt.congr_of_eventuallyEq hgrad).contMDiffWithinAt

/-- A smooth scalar function on an open set has a smooth original Laplacian on
that same set, without requiring a global smooth extension as input. -/
theorem contMDiffOn_laplaceBeltrami {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (laplaceBeltrami I f) U := by
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  intro x hx
  obtain ⟨g, hg, heq⟩ := smooth_extension_on hU hf hx
  have hggrad : ContMDiff I I.tangent ∞
      (fun y => (⟨y, mgradient I g y⟩ : TangentBundle I M)) :=
    contMDiff_mgradient (n := ∞) (by simpa using hg)
  have hLap : laplaceBeltrami I f =ᶠ[𝓝 x] laplaceBeltrami I g := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    exact (laplaceBeltrami_congr_of_eventuallyEq
      (hggrad.contMDiffAt.mdifferentiableAt (by simp)) hy).symm
  have hgLap : ContMDiff I 𝓘(ℝ, ℝ) ∞ (laplaceBeltrami I g) :=
    contMDiff_laplaceBeltrami (m := ∞) (k := ∞)
      (by change (∞ : ℕ∞ω) ≤ ∞; exact le_rfl) (by simp)
      (by change ContMDiff I 𝓘(ℝ, ℝ) ∞ g; exact hg)
  exact (hgLap.contMDiffAt.congr_of_eventuallyEq hLap).contMDiffWithinAt

end TauCeti.Manifold
