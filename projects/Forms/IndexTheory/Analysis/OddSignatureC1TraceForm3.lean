import IndexTheory.Analysis.OddSignatureC1Assembly3
import IndexTheory.Connection.ConnectionLaplacianLinearity
import IndexTheory.Connection.ConnectionLaplacianScalarProduct
import IndexTheory.Geometry.RadialHeatSmoothNeighborhood

/-!
# Linearity of the first-coefficient jet and the basis-free trace form of `c₁ = 0`
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open IndexTheory.HeatTraceC1

section Linearity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem radialHeatLeadingSection_add (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a a' : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (y : M) :
    radialHeatLeadingSection g p (a + a') y =
      radialHeatLeadingSection g p a y + radialHeatLeadingSection g p a' y := by
  simp only [radialHeatLeadingSection, radialTransportAlternatingSection_add, smul_add]

theorem radialHeatLeadingSection_smul (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (r : ℝ) (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (y : M) :
    radialHeatLeadingSection g p (r • a) y = r • radialHeatLeadingSection g p a y := by
  simp only [radialHeatLeadingSection, radialTransportAlternatingSection_smul, smul_comm r]

/-- The first transport source is additive in the initial two-form near the centre. -/
theorem radialHeatFirstSource_add_eventually (g : SmoothRiemannianMetric I M) (p : M)
    (a a' : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ᶠ y in 𝓝 p, radialHeatFirstSource g p (a + a') y =
      radialHeatFirstSource g p a y + radialHeatFirstSource g p a' y := by
  obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatLeadingSection_contMDiffOn g p
  filter_upwards [hU.mem_nhds hpU] with y hy
  have hfun : radialHeatLeadingSection g p (a + a') =
      radialHeatLeadingSection g p a + radialHeatLeadingSection g p a' :=
    funext fun z => radialHeatLeadingSection_add g p a a' z
  have h1 := ((hs 2 a).contMDiffAt (hU.mem_nhds hy)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have h2 := ((hs 2 a').contMDiffAt (hU.mem_nhds hy)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hL := rawBundleConnLap_add_at g ((LeviCivita g).alternating 2) inferInstance h1 h2
  simp only [radialHeatFirstSource]
  rw [hfun, hL, Pi.add_apply, map_add]
  abel

/-- The first transport source is homogeneous in the initial two-form near the centre. -/
theorem radialHeatFirstSource_smul_eventually (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℝ) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ᶠ y in 𝓝 p, radialHeatFirstSource g p (r • a) y = r • radialHeatFirstSource g p a y := by
  obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatLeadingSection_contMDiffOn g p
  filter_upwards [hU.mem_nhds hpU] with y hy
  have hfun : radialHeatLeadingSection g p (r • a) =
      fun z => (fun _ : M => r) z • radialHeatLeadingSection g p a z :=
    funext fun z => radialHeatLeadingSection_smul g p r a z
  have h1 := ((hs 2 a).contMDiffAt (hU.mem_nhds hy)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hL := rawBundleConnLap_smul g ((LeviCivita g).alternating 2)
    (f := fun _ : M => r) contMDiffAt_const h1
  simp only [radialHeatFirstSource]
  rw [hfun, hL, gradientFun_const, map_zero, smul_zero, add_zero, laplacian_const, zero_smul,
    add_zero, map_smul, smul_sub]

private theorem eta_source_mdiff (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, radialHeatFirstSource g p a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p := by
  obtain ⟨UF, hUF, hpUF, _, hsF⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  exact ((hsF a).contMDiffAt (hUF.mem_nhds hpUF)).mdifferentiableAt (by simp)

/-- **Linearity of the first-coefficient jet:** `a ↦ ∇_X (U₁ a)(p)` is additive. -/
theorem radialHeatFirstSection_nabla_center_add (g : SmoothRiemannianMetric I M) (p : M)
    (a a' : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating 2 (radialHeatFirstSection g p (a + a')) p X =
      (LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p X +
        (LeviCivita g).alternating 2 (radialHeatFirstSection g p a') p X := by
  rw [radialHeatFirstSection_nabla_center, radialHeatFirstSection_nabla_center,
    radialHeatFirstSection_nabla_center, ← smul_add]
  congr 1
  have hc := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
    (s := Set.univ) (eta_source_mdiff g p (a + a'))
    (mdifferentiableAt_add_section (eta_source_mdiff g p a) (eta_source_mdiff g p a'))
    Filter.univ_mem (radialHeatFirstSource_add_eventually g p a a')
  have hadd := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.add (s := Set.univ)
    (eta_source_mdiff g p a) (eta_source_mdiff g p a')
  have h : (LeviCivita g).alternating 2 (radialHeatFirstSource g p (a + a')) p =
      (LeviCivita g).alternating 2 (radialHeatFirstSource g p a) p +
        (LeviCivita g).alternating 2 (radialHeatFirstSource g p a') p := hc.trans hadd
  rw [h]
  rfl

/-- **Linearity of the first-coefficient jet:** `a ↦ ∇_X (U₁ a)(p)` is homogeneous. -/
theorem radialHeatFirstSection_nabla_center_smul (g : SmoothRiemannianMetric I M) (p : M)
    (r : ℝ) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating 2 (radialHeatFirstSection g p (r • a)) p X =
      r • (LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p X := by
  rw [radialHeatFirstSection_nabla_center, radialHeatFirstSection_nabla_center, smul_comm]
  congr 1
  have hsm : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, (r • radialHeatFirstSource g p a) y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    mdifferentiableAt_const.smul_section (eta_source_mdiff g p a)
  have hc := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
    (s := Set.univ) (eta_source_mdiff g p (r • a)) hsm
    Filter.univ_mem (radialHeatFirstSource_smul_eventually g p r a)
  have hs := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.smul_const (s := Set.univ)
    r (eta_source_mdiff g p a)
  have h : (LeviCivita g).alternating 2 (radialHeatFirstSource g p (r • a)) p =
      r • (LeviCivita g).alternating 2 (radialHeatFirstSource g p a) p := hc.trans hs
  rw [h]
  rfl

end Linearity

section TraceForm
open Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- A two-covector is determined by its `⋆`-coordinates in a frame. -/
theorem eq_of_starCoord_eq {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    {α β : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ c, starCoord (⇑b) α c = starCoord (⇑b) β c) :
    α = β := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v _
  have hv : (fun i => b (v i)) = ![b (v 0), b (v 1)] := by
    funext i; fin_cases i <;> rfl
  change α (fun i => b (v i)) = β (fun i => b (v i))
  rw [hv, apply_eq_sum_eps3_starCoord, apply_eq_sum_eps3_starCoord]
  simp only [h]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem starCoord_sum_smul_starBasis {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (x : Fin 3 → ℝ) (c : Fin 3) :
    starCoord (⇑b) (∑ d, x d • starBasis b d) c = x c := by
  simp only [Fin.sum_univ_three, starCoord_add, starCoord_smul, starCoord_starBasis]
  fin_cases c <;> simp

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- Reconstruction in the `⋆`-basis. -/
theorem sum_starCoord_smul_starBasis {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ d, starCoord (⇑b) α d • starBasis b d = α :=
  eq_of_starCoord_eq b fun c => starCoord_sum_smul_starBasis b _ c

/-- The `⋆`-basis as a basis of two-covectors; its coordinates are `starCoord`. -/
def starBasisBasis {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) :
    Module.Basis (Fin 3) ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun α c => starCoord (⇑b) α c
      invFun := fun x => ∑ d, x d • starBasis b d
      map_add' := fun α β => funext fun c => starCoord_add _ α β c
      map_smul' := fun r α => funext fun c => starCoord_smul _ r α c
      left_inv := fun α => sum_starCoord_smul_starBasis b α
      right_inv := fun x => funext fun c => starCoord_sum_smul_starBasis b x c }

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem starBasisBasis_apply {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) (c : Fin 3) :
    starBasisBasis b c = starBasis b c := by
  apply eq_of_starCoord_eq b
  intro e
  rw [starBasisBasis, Module.Basis.coe_ofEquivFun]
  change starCoord (⇑b) (∑ d, (Function.update (0 : Fin 3 → ℝ) c 1) d • starBasis b d) e = _
  rw [starCoord_sum_smul_starBasis, starCoord_starBasis]
  by_cases h : e = c
  · subst h; simp
  · simp [h]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem starBasisBasis_repr {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3) :
    (starBasisBasis b).repr α c = starCoord (⇑b) α c := by
  rw [starBasisBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- The `d⋆`-jet endomorphism `a ↦ (d⋆ U₁ a)(p)`, written through the first Levi-Civita jet of
`U₁ a` in a frame. -/
def dStarFirstJetEnd (g : SmoothRiemannianMetric I M) {p : M}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) :
    (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun a := ∑ c, (∑ k, ∑ e, eps3 k e c * starCoord (⇑b)
    ((LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p (b k)) e) • starBasis b c
  map_add' a a' := by
    simp only [radialHeatFirstSection_nabla_center_add, starCoord_add,
      mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' r a := by
    simp only [radialHeatFirstSection_nabla_center_smul, starCoord_smul,
      RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    ring

private theorem eta_starCoord_jetEnd (g : SmoothRiemannianMetric I M) {p : M}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Fin 3) : starCoord (⇑b) (dStarFirstJetEnd g b a) c =
      ∑ k, ∑ e, eps3 k e c * starCoord (⇑b)
        ((LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p (b k)) e :=
  starCoord_sum_smul_starBasis b _ c

/-- **Germ locality:** for every global two-form `β` with the germ of `U₁ a` at `p`,
`(d⋆β)(p)` is the jet endomorphism applied to `a`. -/
theorem dStar3_eq_dStarFirstJetEnd (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hvol : metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (β : DifferentialForm I M 2)
    (hβ : ∀ᶠ y in 𝓝 p, β y = radialHeatCoefficientSection g p 1 a y) :
    Analysis.dStar3 g o β p = dStarFirstJetEnd g b a := by
  obtain ⟨U₁, hU₁, hpU₁, _, hs₁⟩ := radialHeatFirstSection_contMDiffOn g p
  have hU := ((hs₁ a).contMDiffAt (hU₁.mem_nhds hpU₁)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcongr : (LeviCivita g).alternating 2 (fun y => β y) p =
      (LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p :=
    ((LeviCivita g).alternating 2).isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := Set.univ) β.mdifferentiableAt hU Filter.univ_mem hβ
  apply eq_of_starCoord_eq b
  intro c
  rw [starCoord_dStar3 g o p b hON hvol, eta_starCoord_jetEnd, hcongr]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- The basis sum of an endomorphism is its trace. -/
theorem sum_coord_apply_eq_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) :
    ∑ i, b.coord i (T (b i)) = LinearMap.trace ℝ V T := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

end TraceForm

section C1Basisfree
open Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem eta_sum_eps3_eq_trace' (X : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ c, ∑ k, ∑ e, eps3 k e c * X k e c =
      ∑ k, (wedgeStarMatrix k * Matrix.of (X k)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wedgeStarMatrix, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- **The `⋆`-trace of the first-coefficient jet vanishes**, given the structural decomposition
of `a ↦ ∇_{b_k}(tr ∇² U₀ a)(p)` (ZET's step 3). -/
theorem sum_starCoord_firstJet_starBasis_eq_zero (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hΔ : ∃ (κ : ℝ) (N : Fin 3 → Fin 3 → Fin 3 → ℝ), (∀ a k d, N a k d = N a d k) ∧
      ∀ k : Fin 3, ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧
        ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3),
          starCoord (⇑b) ((LeviCivita g).alternating 2 (rawBundleConnLap g
            ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k)) c =
            ∑ e, (S + κ • derivationMatrix (bianchiSkew N k)) c e * starCoord (⇑b) a e) :
    ∑ c, ∑ k, ∑ e, eps3 k e c * starCoord (⇑b)
      ((LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k)) e = 0 := by
  obtain ⟨κ, N, hN, hS⟩ := hΔ
  choose S hSsymm hSeq using hS
  obtain ⟨UF, hUF, hpUF, _, hsF⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  let Lap : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a => rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)
  let Wf : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a y => metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)
  have hnab : ∀ (c k : Fin 3),
      (LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k) =
        (1 / 2 : ℝ) • ((LeviCivita g).alternating 2 (Lap (starBasis b c)) p (b k) -
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) := by
    intro c k
    have hF := ((hsF (starBasis b c)).contMDiffAt (hUF.mem_nhds hpUF)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hWd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y => (⟨y, Wf (starBasis b c) y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
      ((metricTwoFormCurvaturePotential g).contMDiff.contMDiffAt.clm_bundle_apply
        (radialHeatLeadingSection_contMDiffAt g p (starBasis b c))).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hadd := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.add
      (s := Set.univ) hF hWd
    have hsum : (radialHeatFirstSource g p (starBasis b c) + Wf (starBasis b c)) =
        Lap (starBasis b c) := by
      funext y
      simp only [Pi.add_apply, radialHeatFirstSource, Lap, Wf, sub_add_cancel]
    have hadd' : (LeviCivita g).alternating 2 (Lap (starBasis b c)) p =
        (LeviCivita g).alternating 2 (radialHeatFirstSource g p (starBasis b c)) p +
          (LeviCivita g).alternating 2 (Wf (starBasis b c)) p := by
      rw [← hsum]
      exact hadd
    rw [radialHeatFirstSection_nabla_center, hadd']
    simp only [_root_.add_apply, add_sub_cancel_right]
  have hcoord : ∀ c k e, starCoord (⇑b)
      ((LeviCivita g).alternating 2 (radialHeatFirstSection g p (starBasis b c)) p (b k)) e =
      (1 / 2 : ℝ) * ((S k + κ • derivationMatrix (bianchiSkew N k)) e c -
        starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e) := by
    intro c k e
    rw [hnab, starCoord_smul, sub_eq_add_neg, starCoord_add, ← neg_one_smul ℝ,
      starCoord_smul, hSeq k (starBasis b c) e]
    simp only [starCoord_starBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hcoord]
  rw [eta_sum_eps3_eq_trace']
  let SW : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => Matrix.of fun e c =>
    starCoord (⇑b) ((LeviCivita g).alternating 2 (Wf (starBasis b c)) p (b k)) e
  have hSW : ∀ k, (SW k)ᵀ = SW k := by
    intro k
    ext e c
    exact (starCoord_nabla_potential_symm g p b hON (b k) e c).symm
  have hcore := sum_trace_wedgeStar_eq_zero (fun _ => 0) (fun k => (1 / 2 : ℝ) • (S k - SW k))
    (fun k => by rw [Matrix.transpose_smul, Matrix.transpose_sub, hSsymm, hSW])
    ((1 / 2 : ℝ) * κ) N hN
  rw [← hcore]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ext e c
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, zero_smul,
    zero_add, smul_eq_mul, SW]
  ring

/-- **`c₁ = 0` in OSO's basis-free trace form**, given ZET's structural statement at every
point and every positive orthonormal frame: for every basis `b` of two-covectors at `p` and global
`β i` with the germs of `U₁ (b i)`, `Σ_i b.coord i ((d⋆β_i)(p)) = 0`. -/
theorem sum_coord_dStar3_radialHeatCoefficient_one3_of_rawLap_structure
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hΔ : ∀ (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)),
      (∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0) →
      metricVolumeFormAt g o p ![b 0, b 1, b 2] = 1 →
      ∃ (κ : ℝ) (N : Fin 3 → Fin 3 → Fin 3 → ℝ), (∀ a k d, N a k d = N a d k) ∧
        ∀ k : Fin 3, ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧
          ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3),
            starCoord (⇑b) ((LeviCivita g).alternating 2 (rawBundleConnLap g
              ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a)) p (b k)) c =
              ∑ e, (S + κ • derivationMatrix (bianchiSkew N k)) c e * starCoord (⇑b) a e) :
    ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (Analysis.dStar3 g o (β i) p) = 0 := by
  intro p b β hβ
  obtain ⟨b₀, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o p (by norm_num)
  have hvol : metricVolumeFormAt g o p ![b₀ 0, b₀ 1, b₀ 2] = 1 := by
    have h := metricVolumeFormAt_apply_basis g o p b₀ hON hpos
    have hb : (⇑b₀ : Fin 3 → TangentSpace I p) = ![b₀ 0, b₀ 1, b₀ 2] := by
      funext r; fin_cases r <;> rfl
    rwa [hb] at h
  let T := dStarFirstJetEnd g b₀
  have hT : ∀ i, Analysis.dStar3 g o (β i) p = T (b i) := fun i =>
    dStar3_eq_dStarFirstJetEnd g o p b₀ hON hvol (b i) (β i) (hβ i)
  simp only [hT]
  rw [sum_coord_apply_eq_trace, ← sum_coord_apply_eq_trace (starBasisBasis b₀)]
  simp only [starBasisBasis_apply, Module.Basis.coord_apply, starBasisBasis_repr]
  have h := sum_starCoord_firstJet_starBasis_eq_zero g p b₀ hON (hΔ p b₀ hON hvol)
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact eta_starCoord_jetEnd g b₀ (starBasis b₀ c) c

end C1Basisfree

end IndexTheory
