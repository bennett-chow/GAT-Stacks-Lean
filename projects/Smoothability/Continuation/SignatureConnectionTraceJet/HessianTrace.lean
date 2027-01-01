import Continuation.SignatureLeadingTrace.ConnectionTrace
import Continuation.SignatureStarEndomorphism.All

/-! # The Hessian trace in the actual radial two-form frame -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.HomConnectionGen
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem hessian_scalar_deriv_congr {f h : M → ℝ} {y : M}
    (heq : f =ᶠ[𝓝 y] h) : mvfderiv I f y = mvfderiv I h y := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_sum_deriv {ι : Type*} [Fintype ι] (f : ι → M → ℝ)
    {p : M} (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p) (X : TangentSpace I p) :
    mvfderiv I (fun y => ∑ i, f i y) p X = ∑ i, mvfderiv I (f i) p X := by
  have h := (HasMFDerivAt.sum (t := Finset.univ)
    (f' := fun i => mvfderiv I (f i) p)
    (fun i _ => (hf i).hasMFDerivAt)).mfderiv
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [hfun]
  have hh : mvfderiv I (∑ i, f i) p = ∑ i, mvfderiv I (f i) p := h
  rw [hh]
  exact _root_.sum_apply Finset.univ (fun i => mvfderiv I (f i) p) X

omit [T2Space M] [I.Boundaryless] in
private theorem multilinear_eval_mdiff {k : ℕ}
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

omit [I.Boundaryless] in
private theorem star_nabla_local
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {y : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) (fun z => (⟨z, a z⟩ : TotalSpace
      (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y)
    (X : TangentSpace I y) :
    (LeviCivita g).alternating 2 (fun z => metricHodgeStarTwoFormEndomorphism g o z (a z)) y X =
      metricHodgeStarTwoFormEndomorphism g o y ((LeviCivita g).alternating 2 a y X) := by
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y X
  have h := homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)
    (E [⋀^Fin 2]→L[ℝ] ℝ) (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)
    D D S S.mdifferentiableAt Z.mdifferentiableAt ha
  rw [hZ, metricHodgeStarTwoFormEndomorphism_covariantDerivative] at h
  exact sub_eq_zero.mp h.symm

/-- The Hodge-star inserted Hessian trace is the retained connection-product
contraction. The differentiated radial test vectors occur explicitly on the
right; the first-order trace cancellation does not discard these terms. -/
theorem metricHodgeStar_radialTwoFormHessian_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (y : M), y ∈ U → ∀ (X Y : TangentSpace I y),
        ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
          (((LeviCivita g).alternating 2).hessian (LeviCivita g)
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y X Y)
          ![radialTransportSection g p (b (pairLeft i)) y,
            radialTransportSection g p (b (pairRight i)) y] =
        -∑ i : Fin 6, ∑ j : Fin 2, metricHodgeStarTwoFormEndomorphism g o y
          ((LeviCivita g).alternating 2
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y Y)
          (Function.update (fun j => radialTransportSection g p
              (b (![pairLeft i, pairRight i] j)) y) j
            (LeviCivita g (radialTransportSection g p
              (b (![pairLeft i, pairRight i] j))) y X)) := by
  classical
  obtain ⟨V, hV, hpV, hVD, hz⟩ :=
    metricHodgeStar_radialTwoFormConnection_trace_eq_zero g o p b hON hpos
  obtain ⟨W, hW, hpW, _, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  choose A hAp hAD hAs using fun i => radialTransportSection_contMDiffOn g p (b i)
  let U := (V ∩ W) ∩ interior (⋂ i : Fin 4, A i)
  have hU : IsOpen U := (hV.inter hW).inter isOpen_interior
  have hpU : p ∈ U := ⟨⟨hpV, hpW⟩, mem_interior_iff_mem_nhds.mpr (iInter_mem.mpr hAp)⟩
  have hUD : U ⊆ radialTransportSectionDomain g p := fun z hz => hVD hz.1.1
  have hUi (i) : U ⊆ A i := fun z hz => mem_iInter.mp (interior_subset hz.2) i
  refine ⟨U, hU, hpU, hUD, ?_⟩
  intro y hy X Y
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  let α (i : Fin 6) := radialTransportAlternatingSection g p
    (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
  let e (i : Fin 6) (j : Fin 2) := radialTransportSection g p (b (![pairLeft i, pairRight i] j))
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) y Y
  have hα (i) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞ (fun z => (⟨z, α i z⟩ :
    TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    (hforms 2 _).contMDiffAt (hW.mem_nhds hy.1.2)
  have hDα (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z => (⟨z, D (α i) z⟩ : TotalSpace (E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
      (m := 1) ((hα i).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) (by
        norm_num)).mdifferentiableAt (by simp)
  have he (i j) : MDifferentiableAt I I.tangent (T% (e i j)) y :=
    ((hAs (![pairLeft i, pairRight i] j)).contMDiffAt
      (mem_of_superset (hU.mem_nhds hy) (hUi _))).mdifferentiableAt (by simp)
  let β (i : Fin 6) := fun z : M => S z (D (α i) z (Z z))
  have hβ (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z => (⟨z, β i z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    S.mdifferentiableAt.clm_bundle_apply ((hDα i).clm_bundle_apply Z.mdifferentiableAt)
  let f (i : Fin 6) (z : M) := β i z (fun j => e i j z)
  have hf (i) : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) y :=
    multilinear_eval_mdiff (hβ i).alternating_bundle_toMultilinear (he i)
  have hfzero : (fun z => ∑ i : Fin 6, f i z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hV.mem_nhds hy.1.1] with z hzV
    convert hz z hzV (Z z) using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, β]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hdf : ∑ i : Fin 6, mvfderiv I (f i) y X = 0 := by
    rw [← scalar_sum_deriv f hf X,
      hessian_scalar_deriv_congr hfzero, mvfderiv_const, zero_apply]
  have hd (i) := (LeviCivita g).alternating_apply_of_mdifferentiableAt 2 (e i) (hβ i) (he i) X
  have hsum : ∑ i : Fin 6, D (β i) y X (fun j => e i j y) =
      -∑ i : Fin 6, ∑ j : Fin 2, β i y
        (Function.update (fun j => e i j y) j (LeviCivita g (e i j) y X)) := by
    calc
      _ = ∑ i : Fin 6, (mvfderiv I (f i) y X - ∑ j : Fin 2, β i y
          (Function.update (fun j => e i j y) j (LeviCivita g (e i j) y X))) :=
        Finset.sum_congr rfl (fun i _ => hd i)
      _ = _ := by rw [Finset.sum_sub_distrib, hdf, zero_sub]
  have hstar (i) : D (β i) y X = S y (D (fun z => D (α i) z (Z z)) y X) :=
    star_nabla_local g o ((hDα i).clm_bundle_apply Z.mdifferentiableAt) X
  have hH (i) := D.hessian_apply (LeviCivita g) (hDα i) Z.mdifferentiableAt X
  have hcorr : ∑ i : Fin 6, S y (D (α i) y (LeviCivita g Z y X))
      (fun j => e i j y) = 0 := by
    convert hz y hy.1.1 (LeviCivita g Z y X) using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    fin_cases j <;> rfl
  have hfinal : ∑ i : Fin 6, S y (D.hessian (LeviCivita g) (α i) y X (Z y))
      (fun j => e i j y) =
      -∑ i : Fin 6, ∑ j : Fin 2, β i y
        (Function.update (fun j => e i j y) j (LeviCivita g (e i j) y X)) := by
    simp_rw [hH, map_sub, ContinuousAlternatingMap.sub_apply]
    rw [Finset.sum_sub_distrib, hcorr, sub_zero]
    simpa only [hstar] using hsum
  rw [hZ] at hfinal
  convert hfinal using 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    fin_cases j <;> rfl
  · simp only [β, hZ]
    rfl

end IndexTheory
