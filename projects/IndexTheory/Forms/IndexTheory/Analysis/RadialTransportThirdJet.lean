import IndexTheory.Connection.RadialAlternatingJet
import IndexTheory.Connection.RadialAlternatingTransport
import IndexTheory.Connection.RadialAlternatingSmoothNeighborhood
import IndexTheory.Connection.HessianScalarProduct
import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobianLaplacian
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace

/-!
# Third covariant jet of the radial parallel frame at its centre

For the radially parallel extension `σ = τ a` of a `k`-covector `a` at `p`, the third covariant
derivative at `p` is determined by the derivative of the curvature. Here we prove the three
basic symmetries of `∇³σ(p)` and solve them.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology

namespace IndexTheory

section GenericRicci
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] in
/-- A section smooth on an open neighbourhood of `x` agrees near `x` with a global smooth
section. -/
theorem exists_contMDiff_section_eventuallyEq {s : ∀ x, V x} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% s) U) :
    ∃ s' : ∀ x, V x, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s') ∧ ∀ᶠ y in 𝓝 x, s' y = s y := by
  classical
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨fun y => (χ y) • s y, ?_, ?_⟩
  · have hχs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (χ : M → ℝ) y) :=
      χ.contMDiff.of_le (by exact_mod_cast le_top)
    have hUp : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun y => (χ y) • s y)) U :=
      fun y hy => (hχs.contMDiffAt.contMDiffWithinAt).smul_section (hs y hy)
    have hcp : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun y => (χ y) • s y))
        (tsupport χ)ᶜ := by
      apply ((contMDiff_zeroSection ℝ V).contMDiffOn).congr
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy, zeroSection]
    refine contMDiff_of_contMDiffOn_union_of_isOpen hUp hcp ?_ hU
      (isOpen_compl_iff.mpr (isClosed_tsupport χ))
    rw [Set.eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact Or.inl (hχ hy)
    · exact Or.inr hy
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

variable [CompleteSpace E] [IsManifold I 1 M]

omit [CompleteSpace E] in
/-- The Hessian at `x` depends only on the germ of the section. -/
theorem hessian_congr_of_eventuallyEq (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I F V) [hc : CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    {σ τ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% τ) x) (heq : ∀ᶠ y in 𝓝 x, σ y = τ y) :
    D.hessian (LeviCivita g) σ x = D.hessian (LeviCivita g) τ x := by
  have hDs := hc.contMDiffAt (m := 1) hσ (by norm_num)
  have hDt := hc.contMDiffAt (m := 1) hτ (by norm_num)
  have hsnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have htnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% τ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hτ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hdeq : ∀ᶠ y in 𝓝 x, D σ y = D τ y := by
    filter_upwards [heq.eventually_nhds, hsnear, htnear] with y he hs ht
    exact D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht univ_mem he
  exact (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
    F V (LeviCivita g) D).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDs.mdifferentiableAt (by simp)) (hDt.mdifferentiableAt (by simp)) univ_mem hdeq

variable [I.Boundaryless]

/-- **Ricci identity** for the Hessian of a section with respect to the Levi-Civita
connection, for a section smooth near the point. -/
theorem hessian_sub_hessian_swap (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I F V) [hc : CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    {s : ∀ y, V y} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% s) U) (X Y : TangentSpace I x) :
    D.hessian (LeviCivita g) s x X Y - D.hessian (LeviCivita g) s x Y X =
      riemannOp D x X Y (s x) := by
  obtain ⟨s', hs', heq⟩ := exists_contMDiff_section_eventuallyEq hU hx hs
  have hsx : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% s) x := hs.contMDiffAt (hU.mem_nhds hx)
  have hH := hessian_congr_of_eventuallyEq g D (hs'.contMDiffAt.of_le (by simp))
    (hsx.of_le (by simp)) heq
  have hs'x : s' x = s x := heq.self_of_nhds
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨B, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  have hXY := D.hessian_apply_of_contMDiffAt hc (LeviCivita g)
    (hs'.contMDiffAt.of_le (by simp)) B.mdifferentiableAt (A x)
  have hYX := D.hessian_apply_of_contMDiffAt hc (LeviCivita g)
    (hs'.contMDiffAt.of_le (by simp)) A.mdifferentiableAt (B x)
  have hR := riemannOp_apply_smooth D A.contMDiff B.contMDiff hs' (x := x)
  rw [riemannSec_def] at hR
  have htor := (LeviCivita g).torsion_apply (x := x) A.mdifferentiableAt B.mdifferentiableAt
  rw [LeviCivita_torsion_eq_zero g] at htor
  have ht : (LeviCivita g) B x (A x) - (LeviCivita g) A x (B x) =
      VectorField.mlieBracket I (fun y => A y) (fun y => B y) x := by
    have := htor
    simp only [Pi.zero_apply, zero_apply] at this
    exact (sub_eq_zero.mp this.symm)
  rw [← hA, ← hB, ← hH, ← hs'x, hXY, hYX, hR, ← ht]
  unfold covApply
  simp only [map_sub]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M]
  [I.Boundaryless] in
/-- The derivative along a curve of a field vanishing on the parameter set is zero. -/
theorem derivAlongWithin_eq_zero_of_forall_eq_zero (C : CovariantDerivative I F V)
    {γ : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J t) (Z : ∀ s, V (γ s))
    (hZ : ∀ s ∈ J, Z s = 0) : C.derivAlongWithin γ Z J t = 0 := by
  rw [C.derivAlongWithin_congr_of_eventuallyEq (W := fun s => (0 : (∀ x, V x)) (γ s))
    (eventually_nhdsWithin_of_forall hZ) (hZ t ht),
    C.derivAlongWithin_section (σ := (0 : ∀ x, V x)) hγ
      ((contMDiff_zeroSection ℝ V (n := ∞) (IB := I)).mdifferentiableAt (by simp)), C.zero]
  rfl



omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M]
  [I.Boundaryless] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- A covariant derivative commutes with finite sums of differentiable sections. -/
theorem covariantDerivative_finset_sum (C : CovariantDerivative I F V) {ι : Type*}
    (s : Finset ι) (f : ι → ∀ y, V y) {x : M}
    (hf : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% (f i)) x) :
    C (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, C (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun C.zero x
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% (fun y => ∑ i ∈ s, f i y)) x :=
      ContMDiffAt.sum_section (fun i _ => hf i)
    rw [← ih]
    exact C.isCovariantDerivativeOnUniv.add ((hf j).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt one_ne_zero)

end GenericRicci


section RadialThirdJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **The third covariant jet of the radial parallel form at its centre**, evaluated in the
radial parallel frame: `∇_X (∇²(τ a))(τ Y, τ Z)` at `p`. -/
def radialThirdJet (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p) :
    TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ :=
  (LeviCivita g).alternating k (fun y => ((LeviCivita g).alternating k).hessian (LeviCivita g)
    (radialTransportAlternatingSection g p a) y (radialTransportSection g p Y y)
      (radialTransportSection g p Z y)) p X

/-- **The covariant derivative of the curvature acting on the radial parallel form** at its
centre, evaluated in the radial parallel frame: `∇_X (R(τ Y, τ Z)(τ a))` at `p`, i.e.
`(∇_X R)(Y, Z) a`. -/
def radialCurvatureJet (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p) :
    TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ :=
  (LeviCivita g).alternating k (fun y => riemannOp ((LeviCivita g).alternating k) y
    (radialTransportSection g p Y y) (radialTransportSection g p Z y)
      (radialTransportAlternatingSection g p a y)) p X

private theorem radial_smooth3 (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p v)) p := by
  obtain ⟨U, hU, _, hs⟩ := radialTransportSection_contMDiffOn g p v
  exact hs.contMDiffAt hU

private theorem hess_eval_cmdiff (g : SmoothRiemannianMetric I M) {k : ℕ}
    {σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ} {A B : ∀ y : M, TangentSpace I y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) x)
    (hA : ContMDiffAt I I.tangent 1 (T% A) x)
    (hB : ContMDiffAt I I.tangent 1 (T% B) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, ((LeviCivita g).alternating k).hessian (LeviCivita g) σ y (A y) (B y)⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) x := by
  let D := (LeviCivita g).alternating k
  have h1 := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
    (m := 2) hσ (by simp)
  have h2 := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
    (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (LeviCivita g) D) ∞).contMDiffAt (m := 1) h1 (by norm_num)
  exact (h2.clm_bundle_apply hA).clm_bundle_apply hB

/-- **Ricci symmetry of the third jet:** antisymmetrising the last two slots gives the
derivative of the curvature, `∇³σ(X, Y, Z) - ∇³σ(X, Z, Y) = (∇_X R)(Y, Z) a`. -/
theorem radialThirdJet_sub_swap (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p) :
    radialThirdJet g p a X Y Z - radialThirdJet g p a X Z Y =
      radialCurvatureJet g p a X Y Z := by
  obtain ⟨U, hU, hpU, -, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let D := (LeviCivita g).alternating k
  let σ := radialTransportAlternatingSection g p a
  have hσU := hforms k a
  have hσ := hσU.contMDiffAt (hU.mem_nhds hpU)
  let f := fun y => D.hessian (LeviCivita g) σ y (radialTransportSection g p Y y)
    (radialTransportSection g p Z y)
  let h := fun y => D.hessian (LeviCivita g) σ y (radialTransportSection g p Z y)
    (radialTransportSection g p Y y)
  let r := fun y => riemannOp D y (radialTransportSection g p Y y)
    (radialTransportSection g p Z y) (σ y)
  have hf := hess_eval_cmdiff g hσ ((radial_smooth3 g p Y).of_le (by simp))
    ((radial_smooth3 g p Z).of_le (by simp))
  have hh := hess_eval_cmdiff g hσ ((radial_smooth3 g p Z).of_le (by simp))
    ((radial_smooth3 g p Y).of_le (by simp))
  have hrf : ∀ᶠ y in 𝓝 p, f y = (r + h) y := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    have hR := hessian_sub_hessian_swap g D hU hy hσU (radialTransportSection g p Y y)
      (radialTransportSection g p Z y)
    change f y = r y + h y
    rw [← sub_eq_iff_eq_add]
    exact hR
  have hr : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, r y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
    refine (hf.sub_section hh).congr_of_eventuallyEq ?_
    filter_upwards [hrf] with y hy
    change (⟨y, r y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)) = ⟨y, f y - h y⟩
    rw [hy]
    change _ = (⟨y, r y + h y - h y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))
    rw [add_sub_cancel_right]
  have hc := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hf.mdifferentiableAt one_ne_zero) ((hr.add_section hh).mdifferentiableAt one_ne_zero)
    univ_mem hrf
  have ha := D.isCovariantDerivativeOnUniv.add (hr.mdifferentiableAt one_ne_zero)
    (hh.mdifferentiableAt one_ne_zero) (x := p)
  change D f p X - D h p X = D r p X
  rw [hc, ha, add_apply, add_sub_cancel_right]


private theorem radial_center3 (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) : radialTransportSection g p v p = v :=
  radialTransportSection_center g p v (0 : TangentSpace I p)
    (by simpa only [norm_zero] using radialRadius_pos g p)

private theorem radial_first_zero3 (g : SmoothRiemannianMetric I M) (p : M)
    (v X : TangentSpace I p) :
    (LeviCivita g) (radialTransportSection g p v) p X = 0 :=
  radialTransportSection_nabla_center_zero g p v X
    ((radial_smooth3 g p v).mdifferentiableAt (by simp))

/-- The third jet is the Hom-bundle Hessian of `∇σ` at `p`. -/
private theorem radialThirdJet_eq_hessian (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p) :
    (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (LeviCivita g) ((LeviCivita g).alternating k)).hessian (LeviCivita g)
      ((LeviCivita g).alternating k (radialTransportAlternatingSection g p a)) p X Y Z =
      radialThirdJet g p a X Y Z := by
  let D := (LeviCivita g).alternating k
  let DW := HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (LeviCivita g) D
  let σ := radialTransportAlternatingSection g p a
  have hσ := radialTransportAlternatingSection_contMDiffAt g p a
  have h1 := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
    (m := 2) hσ (by simp)
  have h2 := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative DW ∞).contMDiffAt
    (m := 1) h1 (by norm_num)
  have hY := radial_smooth3 g p Y
  have hZ := radial_smooth3 g p Z
  have ha := DW.hessian_apply_of_contMDiffAt inferInstance (LeviCivita g) h1
    (hY.mdifferentiableAt (by simp)) X
  rw [radial_first_zero3] at ha
  have ha2 := ha.trans (sub_eq_self.mpr (DW (D σ) p).toLinearMap.map_zero)
  rw [radial_center3] at ha2
  change DW.hessian (LeviCivita g) (D σ) p X Y Z = _
  rw [ha2]
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p X
  have hγ := (h2.mdifferentiableAt (by simp)).clm_bundle_apply (hY.mdifferentiableAt (by simp))
  have hb := HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
    I M E (TangentSpace I) (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (LeviCivita g) D
    (fun y => DW (D σ) y (radialTransportSection g p Y y)) hγ W.mdifferentiableAt
    (hZ.mdifferentiableAt (by simp))
  rw [hW, radial_first_zero3] at hb
  have hb2 := hb.trans (sub_eq_self.mpr
    (DW (D σ) p (radialTransportSection g p Y p)).toLinearMap.map_zero)
  rw [radial_center3] at hb2
  exact hb2

/-- **First-slot symmetry of the third jet at the centre:** `∇³σ(X, Y, Z) = ∇³σ(Y, X, Z)`
(the curvature of the Hom bundle acts on `∇σ(p) = 0`). -/
theorem radialThirdJet_swap_left (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p) :
    radialThirdJet g p a X Y Z = radialThirdJet g p a Y X Z := by
  obtain ⟨U, hU, hpU, -, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let D := (LeviCivita g).alternating k
  let DW := HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (LeviCivita g) D
  let σ := radialTransportAlternatingSection g p a
  have hDσ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, D σ y⟩ : TotalSpace (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) U :=
    fun y hy => ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := ⊤) ((hforms k a).contMDiffAt (hU.mem_nhds hy)) (by simp)).contMDiffWithinAt
  have hR := hessian_sub_hessian_swap g DW hU hpU hDσ X Y
  have h0 : D σ p = 0 :=
    ContinuousLinearMap.ext fun X' => radialTransportAlternatingSection_nabla_center_zero g p a X'
  rw [h0] at hR
  rw [← radialThirdJet_eq_hessian, ← radialThirdJet_eq_hessian]
  exact congrArg (fun L => L Z) (sub_eq_zero.mp (hR.trans (riemannOp DW p X Y).toLinearMap.map_zero))


/-- The second-order Hom connection `T →L Λᵏ`. -/
private abbrev homCov1 (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
    (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
      (LeviCivita g) ((LeviCivita g).alternating k)

/-- The third-order Hom connection `T →L T →L Λᵏ`. -/
private abbrev homCov2 (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
    (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
      (LeviCivita g) (homCov1 g k)

omit [I.Boundaryless] in
/-- Along a curve with parallel velocity, if `∇σ(c', ·) ≡ 0` then `∇²σ(c', c') ≡ 0`. -/
private theorem hessian_velocity_eq_zero (g : SmoothRiemannianMetric I M) {k : ℕ}
    {σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ} {c : ℝ → M}
    {w : ∀ s, TangentSpace I (c s)} {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c J s)
    (hmf : mfderivWithin 𝓘(ℝ, ℝ) I c J s ((NormedSpace.fromTangentSpace s).symm 1) = w s)
    (hw : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨c t, w t⟩ : TangentBundle I M)) J s)
    (hDw : (LeviCivita g).derivAlongWithin c w J s = 0)
    (hDσ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, (LeviCivita g).alternating k σ y⟩ : TotalSpace (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (c s))
    (hA : ∀ t ∈ J, (LeviCivita g).alternating k σ (c t) (w t) = 0) :
    homCov1 g k ((LeviCivita g).alternating k σ) (c s) (w s) (w s) = 0 := by
  let D := (LeviCivita g).alternating k
  have hL : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ))
      (fun t => (⟨c t, D σ (c t)⟩ : TotalSpace (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) J s :=
    (hDσ.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt s hcd
  have h := CovariantDerivative.derivAlongWithin_clm_apply (LeviCivita g) D c
    (fun t => D σ (c t)) w hL hw
  rw [(homCov1 g k).derivAlongWithin_section hcd (hDσ.mdifferentiableAt (by simp)), hmf, hDw,
    derivAlongWithin_eq_zero_of_forall_eq_zero D hs hcd _ hA] at h
  have hz : D σ (c s) (0 : TangentSpace I (c s)) = 0 := (D σ (c s)).toLinearMap.map_zero
  rw [hz, add_zero] at h
  exact h.symm

private theorem tj_outer (g : SmoothRiemannianMetric I M) {k : ℕ}
    {σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ} {c : ℝ → M}
    {w : ∀ s, TangentSpace I (c s)} {J : Set ℝ} {s : ℝ}
    (hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c J s)
    (hw : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨c t, w t⟩ : TangentBundle I M)) J s)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (c s)) :
    ((LeviCivita g).alternating k).derivAlongWithin c
      (fun t => homCov1 g k ((LeviCivita g).alternating k σ) (c t) (w t) (w t)) J s =
      ((homCov1 g k).derivAlongWithin c
        (fun t => homCov1 g k ((LeviCivita g).alternating k σ) (c t) (w t)) J s) (w s) +
        homCov1 g k ((LeviCivita g).alternating k σ) (c s) (w s)
          ((LeviCivita g).derivAlongWithin c w J s) := by
  let D := (LeviCivita g).alternating k
  let DW := homCov1 g k
  have hDσ := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
    (m := ⊤) hσ (by simp)
  have hHc := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative DW ∞).contMDiffAt
    (m := ⊤) hDσ (by simp)
  have hH0 := (hHc.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt s hcd
  have hHw := MDifferentiableWithinAt.clm_bundle_apply (F₁ := E)
    (F₂ := E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (E₁ := TangentSpace I)
    (E₂ := fun y : M => TangentSpace I y →L[ℝ] (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))
    (b := c) (ϕ := fun t => DW (D σ) (c t)) (v := w) hH0 hw
  exact CovariantDerivative.derivAlongWithin_clm_apply (LeviCivita g) D c
    (fun t => DW (D σ) (c t) (w t)) w hHw hw

private theorem tj_inner (g : SmoothRiemannianMetric I M) {k : ℕ}
    {σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ} {c : ℝ → M}
    {w : ∀ s, TangentSpace I (c s)} {J : Set ℝ} {s : ℝ}
    (hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c J s)
    (hw : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨c t, w t⟩ : TangentBundle I M)) J s)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (c s))
    (hmf : mfderivWithin 𝓘(ℝ, ℝ) I c J s ((NormedSpace.fromTangentSpace s).symm 1) = w s) :
    (homCov1 g k).derivAlongWithin c
        (fun t => homCov1 g k ((LeviCivita g).alternating k σ) (c t) (w t)) J s =
      homCov2 g k (homCov1 g k ((LeviCivita g).alternating k σ)) (c s) (w s) (w s) +
        homCov1 g k ((LeviCivita g).alternating k σ) (c s)
          ((LeviCivita g).derivAlongWithin c w J s) := by
  let D := (LeviCivita g).alternating k
  let DW := homCov1 g k
  have hDσ := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
    (m := ⊤) hσ (by simp)
  have hHc := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative DW ∞).contMDiffAt
    (m := ⊤) hDσ (by simp)
  have hH0 := (hHc.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt s hcd
  have h2 := CovariantDerivative.derivAlongWithin_clm_apply (LeviCivita g) DW c
    (fun t => DW (D σ) (c t)) w hH0 hw
  have h3 := (homCov2 g k).derivAlongWithin_section hcd (hHc.mdifferentiableAt (by simp))
  rw [h3, hmf] at h2
  exact h2

/-- Along a curve with parallel velocity, if `∇²σ(c', c') ≡ 0` then `∇³σ(c', c', c') = 0`. -/
private theorem thirdJet_velocity_eq_zero (g : SmoothRiemannianMetric I M) {k : ℕ}
    {σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ} {c : ℝ → M}
    {w : ∀ s, TangentSpace I (c s)} {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c J s)
    (hw : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨c t, w t⟩ : TangentBundle I M)) J s)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (c s))
    (hmf : mfderivWithin 𝓘(ℝ, ℝ) I c J s ((NormedSpace.fromTangentSpace s).symm 1) = w s)
    (hDw : (LeviCivita g).derivAlongWithin c w J s = 0)
    (hB : ∀ t ∈ J, homCov1 g k ((LeviCivita g).alternating k σ) (c t) (w t) (w t) = 0) :
    homCov2 g k (homCov1 g k ((LeviCivita g).alternating k σ)) (c s) (w s) (w s) (w s) = 0 := by
  have h1 := tj_outer g hcd hw hσ
  rw [tj_inner g hcd hw hσ hmf, hDw,
    derivAlongWithin_eq_zero_of_forall_eq_zero _ hs hcd _ hB] at h1
  have hz1 : homCov1 g k ((LeviCivita g).alternating k σ) (c s) (0 : TangentSpace I (c s)) = 0 :=
    (homCov1 g k ((LeviCivita g).alternating k σ) (c s)).toLinearMap.map_zero
  have hz2 : homCov1 g k ((LeviCivita g).alternating k σ) (c s) (w s)
      (0 : TangentSpace I (c s)) = 0 :=
    (homCov1 g k ((LeviCivita g).alternating k σ) (c s) (w s)).toLinearMap.map_zero
  simp only [hz1, hz2, add_apply, zero_apply, add_zero] at h1
  exact h1.symm


open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
  DifferentialGeometry.Geometry.Riemannian.Geodesic in
/-- **Diagonal of the third jet vanishes** for small directions: along the radial geodesic
`s ↦ exp(s v)` the form `τ a` is parallel and the velocity is parallel, so
`∇³(τ a)(v, v, v) = 0` at the centre. -/
private theorem radialThirdJet_diag_small (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ r > 0, ∀ v : TangentSpace I p, ‖(v : E)‖ < r → radialThirdJet g p a v v v = 0 := by
  obtain ⟨U, hU, hpU, -, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  have hexp : ContinuousAt (fun u : E => (expMap g p (show TangentSpace I p from u) : M)) 0 :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).continuousAt
  have hpre : (fun u : E => (expMap g p (show TangentSpace I p from u) : M)) ⁻¹' U ∈
      𝓝 (0 : E) := by
    apply hexp.preimage_mem_nhds
    change U ∈ 𝓝 (expMap g p (0 : TangentSpace I p))
    rw [expMap_zero]
    exact hU.mem_nhds hpU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min ε (radialRadius g p), lt_min hε (radialRadius_pos g p), fun v hv => ?_⟩
  have hvR : ‖(v : E)‖ < radialRadius g p := lt_of_lt_of_le hv (min_le_right _ _)
  have hvε : ‖(v : E)‖ < ε := lt_of_lt_of_le hv (min_le_left _ _)
  let c : ℝ → M := fun s => expMap g p (s • v)
  let w : ∀ s, TangentSpace I (c s) := fun s => mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)
  let J : Set ℝ := Icc (0 : ℝ) 1
  have hsn : ∀ s ∈ J, ‖s • (v : E)‖ ≤ ‖(v : E)‖ := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hC2r : radialRadius g p < expMapC2Radius g p := by
    unfold radialRadius
    linarith [expMapC2Radius_pos g p]
  have hC2 : ∀ s ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I 2 c s := fun s hs =>
    radialCurve_contMDiffAt2 g p (v : E) s
      (lt_of_le_of_lt (hsn s hs) (hvR.trans hC2r))
  have hσc : ∀ s ∈ J, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialTransportAlternatingSection g p a y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (c s) := fun s hs =>
    (hforms k a).contMDiffAt (hU.mem_nhds
      (hball (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hsn s hs) hvε))))
  have hJu : ∀ s ∈ J, UniqueDiffWithinAt ℝ J s := fun s hs =>
    uniqueDiffOn_Icc zero_lt_one s hs
  have hcd : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I c s := fun s hs =>
    (hC2 s hs).mdifferentiableAt (by norm_num)
  have hmf : ∀ s ∈ J, mfderivWithin 𝓘(ℝ, ℝ) I c J s
      ((NormedSpace.fromTangentSpace s).symm 1) = w s := by
    intro s hs
    rw [mfderivWithin_eq_mfderiv (hJu s hs).uniqueMDiffWithinAt (hcd s hs)]
    rfl
  have hw : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun t => (⟨c t, w t⟩ : TangentBundle I M)) s := fun s hs =>
    sectionAlongCurve_mdifferentiableAt_totalSpace c w (hcd s hs)
      (differentiableAt_chartRepAt_curveVelocity (hC2 s hs))
  have hDw : ∀ s ∈ J, (LeviCivita g).derivAlongWithin c w J s = 0 := by
    intro s hs
    rw [derivAlongWithin_leviCivita_eq_covDerivAlong_of_mdifferentiableAt g c w (hJu s hs)
      (hw s hs) (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := c s))]
    exact covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g c s (hC2 s hs)
      (hasGeodesicEquationAt_expMap_smul g p v
        (mem_expDomain_of_norm_lt_radius g p (lt_of_le_of_lt (hsn s hs) (hvR.trans hC2r))))
  have hA : ∀ s ∈ J, (LeviCivita g).alternating k (radialTransportAlternatingSection g p a)
      (c s) (w s) = 0 := by
    intro s hs
    have h := radialTransportAlternatingSection_derivAlongWithin_radial g p hvR a hs
    rw [((LeviCivita g).alternating k).derivAlongWithin_section
      (hcd s hs).mdifferentiableWithinAt ((hσc s hs).mdifferentiableAt (by simp)), hmf s hs] at h
    exact h
  have hB : ∀ s ∈ J, homCov1 g k ((LeviCivita g).alternating k
      (radialTransportAlternatingSection g p a)) (c s) (w s) (w s) = 0 := fun s hs =>
    hessian_velocity_eq_zero g hs (hcd s hs).mdifferentiableWithinAt (hmf s hs)
      (hw s hs).mdifferentiableWithinAt (hDw s hs)
      ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
        ((LeviCivita g).alternating k) ∞).contMDiffAt (m := ⊤) (hσc s hs) (by simp)) hA
  have h0J : (0 : ℝ) ∈ J := ⟨le_refl _, zero_le_one⟩
  have h3 := thirdJet_velocity_eq_zero g h0J (hcd 0 h0J).mdifferentiableWithinAt
    (hw 0 h0J).mdifferentiableWithinAt (hσc 0 h0J) (hmf 0 h0J) (hDw 0 h0J) hB
  rw [← radialThirdJet_eq_hessian]
  change homCov2 g k (homCov1 g k ((LeviCivita g).alternating k
    (radialTransportAlternatingSection g p a))) p v v v = 0
  have hw0 : w 0 = v := radialCurve_velocity g p v
  rw [hw0] at h3
  have gen : ∀ q : M, c 0 = q → homCov2 g k (homCov1 g k ((LeviCivita g).alternating k
      (radialTransportAlternatingSection g p a))) q v v v = 0 := by
    rintro q rfl
    exact h3
  exact gen p (radialCurve_zero g p v)


omit [FiniteDimensional ℝ E] in
private theorem polarize_cubic {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousConstSMul ℝ W]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] W) (h : ∀ v, T v v v = 0) (x y : V) :
    T x y y + T y x y + T y y x = 0 := by
  have h1 : (T x x y + T x y x + T y x x) + (T x y y + T y x y + T y y x) = 0 := by
    calc _ = T (x + y) (x + y) (x + y) - T x x x - T y y y := by
          simp only [ContinuousLinearMap.map_add, add_apply]
          abel
      _ = 0 := by rw [h, h, h, sub_zero, sub_zero]
  have h2 : -(T x x y + T x y x + T y x x) + (T x y y + T y x y + T y y x) = 0 := by
    calc _ = T (x - y) (x - y) (x - y) - T x x x + T y y y := by
          simp only [ContinuousLinearMap.map_sub, sub_apply]
          abel
      _ = 0 := by rw [h, h, h, sub_zero, add_zero]
  have h3 : (2 : ℝ) • (T x y y + T y x y + T y y x) = 0 := by
    calc (2 : ℝ) • (T x y y + T y x y + T y y x) =
        ((T x x y + T x y x + T y x x) + (T x y y + T y x y + T y y x)) +
          (-(T x x y + T x y x + T y x x) + (T x y y + T y x y + T y y x)) := by
          rw [two_smul]
          abel
      _ = 0 := by rw [h1, h2, add_zero]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- **The contracted third jet at the centre:** `∇³(τ a)(X, Y, Y) = -⅓ (∇_Y R)(Y, X) a`. -/
theorem radialThirdJet_eq_curvatureJet (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    radialThirdJet g p a X Y Y = (-1 / 3 : ℝ) • radialCurvatureJet g p a Y Y X := by
  let T :=
    (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (LeviCivita g) ((LeviCivita g).alternating k)).hessian (LeviCivita g)
      ((LeviCivita g).alternating k (radialTransportAlternatingSection g p a)) p
  have hT : ∀ A B C : TangentSpace I p, radialThirdJet g p a A B C = T A B C :=
    fun A B C => (radialThirdJet_eq_hessian g p a A B C).symm
  have hdiag : ∀ v : TangentSpace I p, T v v v = 0 := by
    obtain ⟨r, hr, hsmall⟩ := radialThirdJet_diag_small g p a
    intro v
    obtain ⟨t, ht0, htv⟩ : ∃ t : ℝ, 0 < t ∧ ‖t • v‖ < r := by
      refine ⟨r / (2 * (‖v‖ + 1)), by positivity, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc r / (2 * (‖v‖ + 1)) * ‖v‖ = r / 2 * (‖v‖ / (‖v‖ + 1)) := by field_simp
        _ < r / 2 * 1 := by gcongr
        _ < r := by linarith
    have h := hsmall (t • v) htv
    rw [hT] at h
    simp only [ContinuousLinearMap.map_smul, smul_apply, smul_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by positivity)
  have hpol := polarize_cubic T hdiag X Y
  rw [← hT, ← hT, ← hT] at hpol
  have hs := radialThirdJet_sub_swap g p a Y Y X
  have hl := radialThirdJet_swap_left g p a Y X Y
  rw [hl] at hpol hs
  have h3 : (3 : ℝ) • radialThirdJet g p a X Y Y = -radialCurvatureJet g p a Y Y X := by
    rw [← hs]
    calc (3 : ℝ) • radialThirdJet g p a X Y Y =
        radialThirdJet g p a X Y Y + radialThirdJet g p a X Y Y +
          radialThirdJet g p a X Y Y := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      _ = -(radialThirdJet g p a Y Y X - radialThirdJet g p a X Y Y) := by
          rw [← sub_eq_zero]
          rw [← hpol]
          abel
  calc radialThirdJet g p a X Y Y = (1 / 3 : ℝ) • ((3 : ℝ) • radialThirdJet g p a X Y Y) := by
        rw [smul_smul]
        norm_num
    _ = (-1 / 3 : ℝ) • radialCurvatureJet g p a Y Y X := by
        rw [h3, smul_neg, ← neg_smul, neg_div]


/-- **Derivative of the connection Laplacian of the radial parallel form at the centre:**
`∇_X(Δ(τ a))(p) = Σ_i ∇³(τ a)(X, e_i, e_i)` for an orthonormal basis `e` of `T_p`. -/
theorem covariantDerivative_laplacian_radialTransport_center (g : SmoothRiemannianMetric I M)
    (p : M) {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I p)
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) (X : TangentSpace I p) :
    (LeviCivita g).alternating k (rawBundleConnLap g ((LeviCivita g).alternating k)
      (radialTransportAlternatingSection g p a)) p X =
      ∑ i, radialThirdJet g p a X (e i) (e i) := by
  obtain ⟨U, hU, hpU, hUD, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let D := (LeviCivita g).alternating k
  let σ := radialTransportAlternatingSection g p a
  have hσ := (hforms k a).contMDiffAt (hU.mem_nhds hpU)
  let f : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
    fun i y => D.hessian (LeviCivita g) σ y (radialTransportSection g p (e i) y)
      (radialTransportSection g p (e i) y)
  have hf : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1 (fun y => (⟨y, f i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    hess_eval_cmdiff g hσ ((radial_smooth3 g p (e i)).of_le (by simp))
      ((radial_smooth3 g p (e i)).of_le (by simp))
  have heq : ∀ᶠ y in 𝓝 p, rawBundleConnLap g D σ y = ∑ i, f i y := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g D inferInstance
      (((hforms k a).contMDiffAt (hU.mem_nhds hy)).of_le (by simp))
      (fun i => radialTransportSection g p (e i) y)
      (fun i j => (radialTransportSection_inner_eq g p (e i) (e j) y (hUD hy)).trans (he i j))
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, ∑ i, f i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p :=
    ContMDiffAt.sum_section (t := f) (fun i _ => hf i)
  have hlap : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, rawBundleConnLap g D σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    change (⟨y, rawBundleConnLap g D σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)) = ⟨y, ∑ i, f i y⟩
    rw [hy]
  have hc := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hlap.mdifferentiableAt one_ne_zero) (hsum.mdifferentiableAt one_ne_zero) univ_mem heq
  change D (rawBundleConnLap g D σ) p X = _
  rw [hc, covariantDerivative_finset_sum D Finset.univ f hf]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rfl


/-- **The covariant derivative of the curvature at the centre, on vectors**, in the radial
parallel frame: `(∇_X R)(Y, Z) w`. -/
def radialVectorCurvatureJet (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z w : TangentSpace I p) : TangentSpace I p :=
  LeviCivita g (fun y => riemannOp (LeviCivita g) y (radialTransportSection g p Y y)
    (radialTransportSection g p Z y) (radialTransportSection g p w y)) p X

omit [T2Space M] [I.Boundaryless] in
private theorem multilinear_eval_mdiff3 {k : ℕ}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    {W : Fin k → ∀ y : M, TangentSpace I y} {p : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ))
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) p)
    (hW : ∀ i, MDifferentiableAt I I.tangent (T% (W i)) p) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A y (fun i => W i y)) p := by
  induction k with
  | zero =>
    have h := (mdifferentiableAt_multilinear_bundle_zero.mp hA).2
    convert h using 1
    funext y
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (hA.multilinear_bundle_curry_left.clm_bundle_apply (hW 0))
      (fun i => hW i.succ)
    convert h using 1
    funext y
    change A y (fun i => W i y) = A y (Fin.cons (W 0 y) (fun i => W i.succ y))
    exact congrArg (A y) (Fin.cons_self_tail (fun i => W i y)).symm

private theorem curv_field_cmdiff (g : SmoothRiemannianMetric I M) (p : M)
    (Y Z w : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (fun y => riemannOp (LeviCivita g) y
      (radialTransportSection g p Y y) (radialTransportSection g p Z y)
        (radialTransportSection g p w y))) p := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  exact (((riemannOp_section_contMDiff g p).clm_bundle_apply
    (radial_smooth3 g p Y)).clm_bundle_apply (radial_smooth3 g p Z)).clm_bundle_apply
      (radial_smooth3 g p w)

/-- The curvature of the radial parallel form, as a section, is differentiable at the centre. -/
private theorem curv_form_cmdiff (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (Y Z : TangentSpace I p) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, riemannOp ((LeviCivita g).alternating k) y
        (radialTransportSection g p Y y) (radialTransportSection g p Z y)
          (radialTransportAlternatingSection g p a y)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
  obtain ⟨U, hU, hpU, -, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let D := (LeviCivita g).alternating k
  let σ := radialTransportAlternatingSection g p a
  have hσU := hforms k a
  have hσ := hσU.contMDiffAt (hU.mem_nhds hpU)
  have hf := hess_eval_cmdiff g hσ ((radial_smooth3 g p Y).of_le (by simp))
    ((radial_smooth3 g p Z).of_le (by simp))
  have hh := hess_eval_cmdiff g hσ ((radial_smooth3 g p Z).of_le (by simp))
    ((radial_smooth3 g p Y).of_le (by simp))
  refine (hf.sub_section hh).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hpU] with y hy
  have hR := hessian_sub_hessian_swap g D hU hy hσU (radialTransportSection g p Y y)
    (radialTransportSection g p Z y)
  change (⟨y, riemannOp D y (radialTransportSection g p Y y) (radialTransportSection g p Z y)
    (σ y)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)) = ⟨y, _ - _⟩
  rw [← hR]

/-- **The curvature jet acts as a derivation:** `(∇_X R)(Y, Z)` on `k`-forms is the derivation
induced by the vector endomorphism `(∇_X R)(Y, Z)`, i.e.
`((∇_X R)(Y, Z) a)(u) = -Σ_j a(u₁, …, (∇_X R)(Y, Z) u_j, …, u_k)`. -/
theorem radialCurvatureJet_apply (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y Z : TangentSpace I p)
    (u : Fin k → TangentSpace I p) :
    radialCurvatureJet g p a X Y Z u =
      -∑ j, a (Function.update u j (radialVectorCurvatureJet g p X Y Z (u j))) := by
  classical
  let D := (LeviCivita g).alternating k
  let σ := radialTransportAlternatingSection g p a
  let W : Fin k → ∀ y : M, TangentSpace I y := fun i => radialTransportSection g p (u i)
  let Vf : Fin k → ∀ y : M, TangentSpace I y := fun i y => riemannOp (LeviCivita g) y
    (radialTransportSection g p Y y) (radialTransportSection g p Z y) (W i y)
  let f := fun i y => σ y (Function.update (fun j => W j y) i (Vf i y))
  have hσ := radialTransportAlternatingSection_contMDiffAt g p a
  have hW (i : Fin k) := radial_smooth3 g p (u i)
  have hV (i : Fin k) := curv_field_cmdiff g p Y Z (u i)
  have hWzero (i : Fin k) (Q : TangentSpace I p) : (LeviCivita g) (W i) p Q = 0 :=
    radial_first_zero3 g p (u i) Q
  have hWval (i : Fin k) : W i p = u i := radial_center3 g p (u i)
  have hU (i j : Fin k) : MDifferentiableAt I I.tangent
      (T% (Function.update W i (Vf i) j)) p := by
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using (hV i).mdifferentiableAt (by simp)
    · simpa only [Function.update_of_ne h] using (hW j).mdifferentiableAt (by simp)
  have hfun (i : Fin k) (y : M) :
      (fun j => Function.update W i (Vf i) j y) = Function.update (fun j => W j y) i (Vf i y) := by
    funext j
    by_cases h : j = i <;> simp [h]
  have hf (i : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p := by
    simpa only [hfun, ContinuousAlternatingMap.coe_toContinuousMultilinearMap, f] using
      multilinear_eval_mdiff3 ((hσ.mdifferentiableAt (by simp)).alternating_bundle_toMultilinear)
        (hU i)
  have hdf (i : Fin k) : mvfderiv I (f i) p X =
      a (Function.update u i (radialVectorCurvatureJet g p X Y Z (u i))) := by
    have hh := (LeviCivita g).alternating_apply_of_mdifferentiableAt k
      (Function.update W i (Vf i)) (hσ.mdifferentiableAt (by simp)) (hU i) X
    rw [radialTransportAlternatingSection_nabla_center_zero] at hh
    change (0 : ℝ) = mvfderiv I (fun y => σ y (fun j => Function.update W i (Vf i) j y)) p X - _
      at hh
    simp only [hfun] at hh
    have heq : mvfderiv I (f i) p X =
        ∑ j, σ p (Function.update (fun l => Function.update W i (Vf i) l p) j
          ((LeviCivita g) (Function.update W i (Vf i) j) p X)) := by
      simpa only [hfun, f] using sub_eq_zero.mp hh.symm
    rw [heq, Finset.sum_eq_single i]
    · simp only [Function.update_self, hfun, hWval, Function.update_idem,
        radialTransportAlternatingSection_center, σ, Vf, W]
      rfl
    · intro j _ hji
      rw [Function.update_of_ne hji, hWzero]
      exact (σ p).map_update_zero _ j
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hβ := (curv_form_cmdiff g p a Y Z).mdifferentiableAt one_ne_zero
  have hout := (LeviCivita g).alternating_apply_of_mdifferentiableAt k W hβ
    (fun i => (hW i).mdifferentiableAt (by simp)) X
  simp only [hWval, hWzero, ContinuousAlternatingMap.map_update_zero,
    Finset.sum_const_zero, sub_zero] at hout
  have hfeq : (fun y => riemannOp D y (radialTransportSection g p Y y)
      (radialTransportSection g p Z y) (σ y) (fun i => W i y)) = fun y => -∑ i, f i y := by
    funext y
    exact riemannOp_alternating_apply g k y _ _ (σ y) (fun i => W i y)
  rw [hfeq] at hout
  have hneg : mvfderiv I (fun y => -∑ i, f i y) p X = -mvfderiv I (fun y => ∑ i, f i y) p X :=
    congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L X)
      (mvfderiv_neg (I := I) (g := fun y => ∑ i, f i y) (x := p))
  rw [hneg, mvfderiv_finset_sum_apply_at Finset.univ f X (fun i _ => hf i)] at hout
  change radialCurvatureJet g p a X Y Z (fun i => u i) = _ at hout
  exact hout.trans (by simp only [hdf])


section LeadingWeight
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

private theorem weight_mvfderiv_centre (g : SmoothRiemannianMetric I M) (p : M) :
    mvfderiv I (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p = 0 := by
  have hφ : HasMFDerivAt I 𝓘(ℝ, E) (normalChartAt g p) p
      (mfderiv I 𝓘(ℝ, E) (normalChartAt g p) p) :=
    (((normalChartAt_contMDiffOn g p).contMDiffAt
      ((normalChartAt g p).open_source.mem_nhds (normalChartAt_source g p))).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
  have hh : HasFDerivAt (fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹)
      (0 : E →L[ℝ] ℝ) (normalChartAt g p p) := by
    rw [normalChartAt_centre, ← fderiv_normalJacobian_inv_sqrt_zero g p]
    exact ((contDiffAt_normalJacobian_inv_sqrt_zero g p).differentiableAt (by simp)).hasFDerivAt
  have hc := hh.hasMFDerivAt.comp p hφ
  have hm : mfderiv I 𝓘(ℝ, ℝ)
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p = 0 := by
    rw [show (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) =
      (fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹) ∘ (normalChartAt g p) from rfl,
      hc.mfderiv]
    exact ContinuousLinearMap.zero_comp _
  ext X
  simp only [mvfderiv, hm, ContinuousLinearMap.comp_zero, zero_apply]

private theorem weight_centre (g : SmoothRiemannianMetric I M) (p : M) :
    (Real.sqrt (normalJacobian g p (normalChartAt g p p)))⁻¹ = 1 := by
  simp only [normalChartAt_centre, normalJacobian_inv_sqrt_zero]

omit [I.Boundaryless] in
/-- A scalar function smooth near `p`, differentiated in a smooth direction, is `C¹`. -/
private theorem scalar_dir_cmdiff {f : M → ℝ} {A : ∀ y : M, TangentSpace I y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hA : ContMDiffAt I I.tangent 1 (T% A) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun y => mvfderiv I f y (A y)) x := by
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mpr hf
  have h := ((CovariantDerivative.trivial_contMDiff I M ℝ ∞).contMDiffAt (m := 1) hfS
    (by simp)).clm_bundle_apply hA
  exact (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mp h

/-- The scalar Hessian of a smooth function, evaluated on smooth fields, is `C¹`. -/
private theorem scalar_hess_cmdiff (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {A B : ∀ y : M, TangentSpace I y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hA : ContMDiffAt I I.tangent 1 (T% A) x)
    (hB : ContMDiffAt I I.tangent 1 (T% B) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun y => (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) f y (A y) (B y)) x := by
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mpr hf
  have h1 := (CovariantDerivative.trivial_contMDiff I M ℝ ∞).contMDiffAt (m := 2) hfS (by simp)
  have h2 := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
    (HomConnectionGen.homBundleCovariantDerivativeGen I M E (TangentSpace I) ℝ (Trivial M ℝ)
      (LeviCivita g) (CovariantDerivative.trivial I M ℝ)) ∞).contMDiffAt (m := 1) h1 (by norm_num)
  have h3 := (h2.clm_bundle_apply hA).clm_bundle_apply hB
  exact (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mp h3


/-- **Derivative of the connection Laplacian of the leading radial coefficient at the centre:**
for `U₀ a = J^{-1/2} τ a`, `∇_X(Δ U₀ a)(p) = c · a + Σ_i ∇³(τ a)(X, e_i, e_i)` with a scalar `c`
independent of `a` (it comes from the third derivative of the normal-Jacobian weight). -/
theorem covariantDerivative_laplacian_weightedRadial_center (g : SmoothRiemannianMetric I M)
    (p : M) {k : ℕ} (e : Fin (Module.finrank ℝ E) → TangentSpace I p)
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) (X : TangentSpace I p) :
    ∃ c : ℝ, ∀ a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ,
      (LeviCivita g).alternating k (rawBundleConnLap g ((LeviCivita g).alternating k)
        (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
          radialTransportAlternatingSection g p a y)) p X =
        c • a + ∑ i, radialThirdJet g p a X (e i) (e i) := by
  classical
  obtain ⟨U, hU, hpU, hUD, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let f : M → ℝ := fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹
  let S : Set M := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  have hS : IsOpen S := (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
    (normalChartAt g p).open_source Metric.isOpen_ball
  have hpS : p ∈ S := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (expMapC2Radius_pos g p)
  have hfS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f S := contMDiffOn_normalJacobian_inv_sqrt g p
  have hfp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p := hfS.contMDiffAt (hS.mem_nhds hpS)
  let Ef : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y :=
    fun i => radialTransportSection g p (e i)
  have hE : ∀ i, ContMDiffAt I I.tangent 1 (T% (Ef i)) p := fun i =>
    (radial_smooth3 g p (e i)).of_le (by simp)
  let q : Fin (Module.finrank ℝ E) → M → ℝ := fun i y => mvfderiv I f y (Ef i y)
  let r : Fin (Module.finrank ℝ E) → M → ℝ := fun i y =>
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) f y (Ef i y) (Ef i y)
  have hq : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) 1 (q i) p := fun i => scalar_dir_cmdiff hfp (hE i)
  have hr : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) 1 (r i) p := fun i => scalar_hess_cmdiff g hfp (hE i) (hE i)
  refine ⟨∑ i, mvfderiv I (r i) p X, fun a => ?_⟩
  let D := (LeviCivita g).alternating k
  let σ := radialTransportAlternatingSection g p a
  have hσ := (hforms k a).contMDiffAt (hU.mem_nhds hpU)
  let h : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
    fun i y => D.hessian (LeviCivita g) σ y (Ef i y) (Ef i y)
  let gg : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
    fun i y => D σ y (Ef i y)
  have hh : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, h i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    hess_eval_cmdiff g hσ (hE i) (hE i)
  have hgg : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, gg i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) hσ (by simp)).clm_bundle_apply (hE i)
  have hσ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := hσ.of_le (by simp)
  let P := fun i y => f y • h i y
  let Q := fun i y => q i y • gg i y
  let C := fun i y => r i y • σ y
  let T := fun i y => P i y + Q i y + Q i y + C i y
  have hP : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, P i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hfp.of_le (by simp)).smul_section (hh i)
  have hQ : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, Q i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hq i).smul_section (hgg i)
  have hC : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, C i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hr i).smul_section hσ1
  have hPQ : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, P i y + Q i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hP i).add_section (hQ i)
  have hPQQ : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, P i y + Q i y + Q i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hPQ i).add_section (hQ i)
  have hT : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, T i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := fun i =>
    (hPQQ i).add_section (hC i)
  have heq : ∀ᶠ y in 𝓝 p, rawBundleConnLap g D (fun z => f z • σ z) y = ∑ i, T i y := by
    filter_upwards [hU.mem_nhds hpU, hS.mem_nhds hpS] with y hyU hyS
    have hfy := hfS.contMDiffAt (hS.mem_nhds hyS)
    have hσy := (hforms k a).contMDiffAt (hU.mem_nhds hyU)
    rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g D inferInstance
      (σ := fun z => f z • σ z) ((hfy.smul_section hσy).of_le (by simp)) (fun i => Ef i y)
      (fun i j => (radialTransportSection_inner_eq g p (e i) (e j) y (hUD hyU)).trans (he i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact CovariantDerivative.hessian_smul D (LeviCivita g) (hfy.of_le (by simp))
      (hσy.of_le (by simp)) (Ef i y) (Ef i y)
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, ∑ i, T i y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p :=
    ContMDiffAt.sum_section (t := T) (fun i _ => hT i)
  have hlap : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, rawBundleConnLap g D (fun z => f z • σ z) y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    change (⟨y, rawBundleConnLap g D (fun z => f z • σ z) y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)) = ⟨y, ∑ i, T i y⟩
    rw [hy]
  have hc := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hlap.mdifferentiableAt one_ne_zero) (hsum.mdifferentiableAt one_ne_zero) univ_mem heq
  have hf0 : f p = 1 := weight_centre g p
  have hdf0 : mvfderiv I f p = 0 := weight_mvfderiv_centre g p
  have hDσ0 : D σ p = 0 :=
    ContinuousLinearMap.ext fun X' => radialTransportAlternatingSection_nabla_center_zero g p a X'
  have hσ0 : σ p = a := radialTransportAlternatingSection_center g p a
  have hTi : ∀ i, D (T i) p X =
      radialThirdJet g p a X (e i) (e i) + mvfderiv I (r i) p X • a := by
    intro i
    have e1 := D.isCovariantDerivativeOnUniv.add ((hPQQ i).mdifferentiableAt one_ne_zero)
      ((hC i).mdifferentiableAt one_ne_zero) (x := p)
    have e2 := D.isCovariantDerivativeOnUniv.add ((hPQ i).mdifferentiableAt one_ne_zero)
      ((hQ i).mdifferentiableAt one_ne_zero) (x := p)
    have e3 := D.isCovariantDerivativeOnUniv.add ((hP i).mdifferentiableAt one_ne_zero)
      ((hQ i).mdifferentiableAt one_ne_zero) (x := p)
    have lP := D.isCovariantDerivativeOnUniv.leibniz ((hh i).mdifferentiableAt one_ne_zero)
      ((hfp.mdifferentiableAt (by simp))) (x := p)
    have lQ := D.isCovariantDerivativeOnUniv.leibniz ((hgg i).mdifferentiableAt one_ne_zero)
      ((hq i).mdifferentiableAt one_ne_zero) (x := p)
    have lC := D.isCovariantDerivativeOnUniv.leibniz (hσ1.mdifferentiableAt one_ne_zero)
      ((hr i).mdifferentiableAt one_ne_zero) (x := p)
    change D (fun y => P i y + Q i y + Q i y + C i y) p X = _
    change D ((fun y => P i y + Q i y + Q i y) + C i) p = _ at e1
    change D ((fun y => P i y + Q i y) + Q i) p = _ at e2
    change D (P i + Q i) p = _ at e3
    change D (f • h i) p = _ at lP
    change D (q i • gg i) p = _ at lQ
    change D (r i • σ) p = _ at lC
    have hq0 : q i p = 0 := by
      change mvfderiv I f p (Ef i p) = 0
      rw [hdf0]
      rfl
    have hgg0 : gg i p = 0 := by
      change D σ p (Ef i p) = 0
      rw [hDσ0]
      rfl
    have e1' : D (fun y => P i y + Q i y + Q i y + C i y) p =
        D (fun y => P i y + Q i y + Q i y) p + D (C i) p := e1
    have e2' : D (fun y => P i y + Q i y + Q i y) p = D (fun y => P i y + Q i y) p + D (Q i) p := e2
    have e3' : D (fun y => P i y + Q i y) p = D (P i) p + D (Q i) p := e3
    have lP' : D (P i) p = f p • D (h i) p + (mvfderiv I f p).smulRight (h i p) := lP
    have lQ' : D (Q i) p = q i p • D (gg i) p + (mvfderiv I (q i) p).smulRight (gg i p) := lQ
    have lC' : D (C i) p = r i p • D σ p + (mvfderiv I (r i) p).smulRight (σ p) := lC
    rw [e1', e2', e3', lP', lQ', lC', hf0, hdf0, hq0, hgg0, hDσ0, hσ0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, one_smul, zero_smul,
      smul_zero, zero_apply, add_zero, zero_add]
    rfl
  change D (rawBundleConnLap g D (fun z => f z • σ z)) p X = _
  rw [hc, covariantDerivative_finset_sum D Finset.univ T hT]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i _ => hTi i), Finset.sum_add_distrib, ← Finset.sum_smul,
    add_comm]


/-- **Structure of `∇_X(Δ U₀)` at the centre** (the input to the `c₁` trace): for the leading
radial heat coefficient `U₀ a = J^{-1/2} τ a` (definitionally `radialHeatLeadingSection g p a`)
and an orthonormal basis `e` of `T_p`, there is a scalar `c` (independent of `a`) with
`∇_X(Δ U₀ a)(p) = c · a - ⅓ D_T a`, `T = Σ_i (∇_{e_i} R)(e_i, X)`, where `D_T a (u) =
-Σ_j a(u₁, …, T u_j, …, u_k)` is the derivation of `a` by `T`. Written out:
`∇_X(Δ U₀ a)(p)(u) = c · a(u) + ⅓ Σ_i Σ_j a(u₁, …, (∇_{e_i} R)(e_i, X) u_j, …, u_k)`. -/
theorem covariantDerivative_laplacian_leadingRadial_structure (g : SmoothRiemannianMetric I M)
    (p : M) {k : ℕ} (e : Fin (Module.finrank ℝ E) → TangentSpace I p)
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) (X : TangentSpace I p) :
    ∃ c : ℝ, ∀ (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (u : Fin k → TangentSpace I p),
      (LeviCivita g).alternating k (rawBundleConnLap g ((LeviCivita g).alternating k)
        (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
          radialTransportAlternatingSection g p a y)) p X u =
        c * a u + (1 / 3 : ℝ) * ∑ i, ∑ j,
          a (Function.update u j (radialVectorCurvatureJet g p (e i) (e i) X (u j))) := by
  obtain ⟨c, hc⟩ := covariantDerivative_laplacian_weightedRadial_center g p (k := k) e he X
  refine ⟨c, fun a u => ?_⟩
  rw [hc a, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [radialThirdJet_eq_curvatureJet, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    radialCurvatureJet_apply]
  ring

end LeadingWeight

end RadialThirdJet

end IndexTheory
