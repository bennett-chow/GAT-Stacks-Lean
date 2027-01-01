/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.DistanceCalculus
import RicciFlow.Analysis.ODE.EulerUniqueness
/-!
# Intrinsic radial uniqueness on an actual normal domain

The operator is one half the gradient of actual squared Riemannian distance.
A retained-base exponential graph supplies the inverse and the radial
calculus. Each selected fiber is star-convex; in particular the full normal
metric ball is an admissible domain. Arbitrary chart intersections are not.

The scalar Euler argument includes zero-dimensional models and the center.
It uses only a positive homogeneous factor and differentiability of the
actual scalar functions, not a normalization of that factor. The equation
is required throughout the domain. This module does not construct transport
coefficients or a heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual Euler derivative in normal geometry: one half the inner product
of the squared-distance gradient with the gradient of the scalar test. -/
def normalRadialDerivative (g : SmoothRiemannianMetric I M) (p : M) (f : M → ℝ)
    (x : M) : ℝ :=
  (1 / 2 : ℝ) * g.inner x
    (gradientFun g (fun z => (riemannianEDistOf g p z).toReal ^ 2) x)
    (gradientFun g f x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The actual radial differential operator respects subtraction of differentiable tests. -/
theorem normalRadialDerivative_sub (g : SmoothRiemannianMetric I M) (p : M)
    {f h : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    normalRadialDerivative g p (fun y => f y - h y) x =
      normalRadialDerivative g p f x - normalRadialDerivative g p h x := by
  simp only [normalRadialDerivative, gradientFun_sub g hf hh, map_sub, mul_sub]

private theorem radial_derivative_all_dimensions
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M)
    (hcomplete : RiemannianMetricComplete (g t))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (u : TangentSpace I p)
    (hu : (t, (⟨p, u⟩ : TangentBundle I M)) ∈ Φ.source)
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (expMap (g t) p u)) :
    HasDerivAt (fun a : ℝ => f (expMap (g t) p (a • u)))
      ((1 / 2 : ℝ) * (g t).inner (expMap (g t) p u)
        (gradientFun (g t) (fun z => (riemannianEDistOf (g t) p z).toReal ^ 2)
          (expMap (g t) p u))
        (gradientFun (g t) f (expMap (g t) p u))) 1 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hu0 : u = 0 := @Subsingleton.elim E _ _ _
    have hg : gradientFun (g t) f (expMap (g t) p u) = 0 := @Subsingleton.elim E _ _ _
    simp only [hg, map_zero, mul_zero, hu0, smul_zero]
    exact hasDerivAt_const 1 _
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact hasDerivAt_comp_expMap_smul_of_parameter_graph g t p hcomplete Φ hF hd u hu f hf

/-- Actual geometric homogeneous radial equations have no continuous singular
modes on a star-convex normal slice. No center value is imposed at positive order. -/
theorem eq_zero_of_normal_radial_equation
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M)
    (hcomplete : RiemannianMetricComplete (g t))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hstar : StarConvex ℝ 0 {v : TangentSpace I p |
      (t, (⟨p, v⟩ : TangentBundle I M)) ∈ Φ.source})
    (a δ B : M → ℝ) (j : ℕ)
    (ha : MDifferentiableOn I 𝓘(ℝ, ℝ) a {x | (t, p, x) ∈ Φ.target})
    (hδ : MDifferentiableOn I 𝓘(ℝ, ℝ) δ {x | (t, p, x) ∈ Φ.target})
    (hapos : ∀ x, (t, p, x) ∈ Φ.target → 0 < a x)
    (haeq : ∀ x, (t, p, x) ∈ Φ.target →
      normalRadialDerivative (g t) p a x + B x * a x = 0)
    (hδeq : ∀ x, (t, p, x) ∈ Φ.target →
      normalRadialDerivative (g t) p δ x + (B x + j) * δ x = 0)
    (hzero : j = 0 → δ p = 0) :
    ∀ x, (t, p, x) ∈ Φ.target → δ x = 0 := by
  obtain ⟨Ψ, hsrc, htgt, hΨ⟩ := exists_expMap_slice_diffeomorph_of_parameter_graph g Φ hF t p
  intro x hx
  have hx' : x ∈ Ψ.target := by rw [htgt]; exact hx
  let v : TangentSpace I p := Ψ.invFun x
  have hv : (t, (⟨p, v⟩ : TangentBundle I M)) ∈ Φ.source := by
    have h := Ψ.map_target hx'
    rw [hsrc] at h
    exact h
  have hexp : expMap (g t) p v = x := by
    have h := Ψ.right_inv hx'
    change Ψ.toFun (Ψ.invFun x) = x at h
    rwa [hΨ] at h
  let c : ℝ → M := fun s => expMap (g t) p (s • v)
  have hcs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (t, (⟨p, s • v⟩ : TangentBundle I M)) ∈ Φ.source := hstar.smul_mem hv hs.1 hs.2
  have hct (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (t, p, c s) ∈ Φ.target := by
    have h := Φ.map_source (hcs s hs)
    change Φ.toFun (t, (⟨p, s • v⟩ : TangentBundle I M)) ∈ Φ.target at h
    rwa [hF] at h
  have hc : ContinuousOn c (Icc 0 1) := by
    have hsm : Continuous (fun s : ℝ => s • (Ψ.invFun x : E)) :=
      continuous_id.smul continuous_const
    have h := Ψ.contMDiffOn_toFun.continuousOn.comp
      hsm.continuousOn (fun s hs => by
        rw [hsrc]; exact hcs s hs)
    simp only [hΨ, Function.comp_def] at h
    convert h using 1
    funext s
    congr 1
  have hopen : IsOpen {x : M | (t, p, x) ∈ Φ.target} := by
    rw [← htgt]
    exact Ψ.open_target
  have hda (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) a (c s) := ha.mdifferentiableAt (hopen.mem_nhds (hct s hs))
  have hdδ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) δ (c s) := hδ.mdifferentiableAt (hopen.mem_nhds (hct s hs))
  have hcurve (f : M → ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1)
      (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s)) :
      HasDerivAt (fun r => f (c r)) (normalRadialDerivative (g t) p f (c s) / s) s := by
    have h := radial_derivative_all_dimensions g t p hcomplete Φ hF hd
      (s • v) (hcs s (Ioo_subset_Icc_self hs)) f hf
    have hs0 : s ≠ 0 := ne_of_gt hs.1
    have hdiv : HasDerivAt (fun r : ℝ => r / s) (1 / s) s :=
      (hasDerivAt_id s).div_const s
    have h' : HasDerivAt (fun r : ℝ => f (expMap (g t) p (r • (s • v))))
        (normalRadialDerivative (g t) p f (c s)) (s / s) := by
      simpa only [div_self hs0, normalRadialDerivative, c] using h
    have hh := h'.comp s (h := fun r : ℝ => r / s) hdiv
    convert hh using 1
    · funext r
      simp only [Function.comp_def, c, smul_smul, div_mul_cancel₀ _ hs0]
    · simp only [normalRadialDerivative, mul_one_div]
  let z : ℝ → ℝ := fun s => δ (c s) / a (c s)
  have hzc : ContinuousOn z (Icc 0 1) :=
    (hδ.continuousOn.comp hc hct).div (ha.continuousOn.comp hc hct)
      (fun s hs => ne_of_gt (hapos (c s) (hct s hs)))
  have hzd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt z (-(j : ℝ) / s * z s) s := by
    have hs' := Ioo_subset_Icc_self hs
    have hs0 : s ≠ 0 := ne_of_gt hs.1
    have ha0 : a (c s) ≠ 0 := ne_of_gt (hapos (c s) (hct s hs'))
    have hh := (hcurve δ s hs (hdδ s hs')).div (hcurve a s hs (hda s hs')) ha0
    apply hh.congr_deriv
    have heqa := haeq (c s) (hct s hs')
    have heqδ := hδeq (c s) (hct s hs')
    have hRa : normalRadialDerivative (g t) p a (c s) = -B (c s) * a (c s) := by linarith
    have hRδ : normalRadialDerivative (g t) p δ (c s) = -(B (c s) + j) * δ (c s) := by linarith
    rw [hRa, hRδ]
    dsimp only [z]
    field_simp
    ring
  have hz0 : j = 0 → z 0 = 0 := by
    intro hj
    simp only [z, c, zero_smul, expMap_zero, hzero hj, zero_div]
  have hz1 := RadialTransport.eq_zero_of_euler_equation j z hzc hzd hz0
  have ha1 : a x ≠ 0 := ne_of_gt (hapos x hx)
  have hz1' : δ x / a x = 0 := by
    simpa only [z, c, one_smul, hexp] using hz1
  exact (div_eq_zero_iff.mp hz1').resolve_right ha1

end DifferentialGeometry.Geometry.Riemannian.Exponential
