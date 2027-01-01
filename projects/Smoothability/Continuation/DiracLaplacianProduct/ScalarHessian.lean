import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-! Local scalar Hessian calculus for the original Riemannian operators. -/

noncomputable section
open Bundle Set Topology Riemannian.Tensor
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- A C² germ has a differentiable gradient for the given Riemannian metric. -/
theorem mdifferentiableAt_mgradient {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I I.tangent
      (fun y => (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by norm_num)).mp hf
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  have hG : ContMDiffAt I I.tangent 1
      (fun y => (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
    refine contMDiffAt_rieszDual x (mem_chart_source H x) fun j => ?_
    have hframe := contMDiffOn_chartLocalFrame (I := I) (n := 1) x j
    rw [TangentBundle.trivializationAt_baseSet] at hframe
    have hD := ((hfU.mono hVU).mono inter_subset_left).contMDiffOn_mvfderiv_apply
      (hV.inter (chartAt H x).open_source) (hframe.mono inter_subset_right)
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact hD.contMDiffAt ((hV.inter (chartAt H x).open_source).mem_nhds
      ⟨hxV, mem_chart_source H x⟩)
  exact hG.mdifferentiableAt one_ne_zero

/-- The actual scalar Hessian is the corrected second directional derivative of a C² germ. -/
theorem hessian_apply_eq_mvfderiv_sub_of_contMDiffAt
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (V W : (y : M) → TangentSpace I y)
    (hW : MDifferentiableAt I I.tangent (fun y => (⟨y, W y⟩ : TangentBundle I M)) x) :
    hessian I f x (V x) (W x) =
      mvfderiv I (fun y => mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x ((CovariantDerivative.leviCivitaConnection I M W) x (V x)) := by
  have hinner :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      V (σ := mgradient I f) (τ := W) (mdifferentiableAt_mgradient hf) hW
  have hEq : (fun y => inner ℝ (mgradient I f y) (W y)) =
      (fun y => mvfderiv I f y (W y)) := by
    funext y
    exact inner_mgradient (W y)
  rw [hEq] at hinner
  have hgrad := inner_mgradient (I := I) (f := f) (x := x)
    ((CovariantDerivative.leviCivitaConnection I M W) x (V x))
  rw [hessian_def]
  dsimp only [Function.comp_apply] at hinner
  linarith

end TauCeti.Manifold
