import IndexTheory.Connection.RadialAlternatingPullback
import IndexTheory.Connection.RadialAlternatingSmoothNeighborhood
import IndexTheory.Geometry.MetricHodgeStarRadialTransport

/-! # Signature cancellation in the actual radial two-form connection -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4

private theorem wedge_complement_right {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (i : Fin 6) (j : Fin 2) (u : V) :
    elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
      ![u, b (![pairLeft i.rev, pairRight i.rev] j)] = 0 := by
  rw [elementaryCovector_apply]
  change Matrix.det !![b.cDualBasis (pairLeft i) u,
      b.cDualBasis (pairLeft i) (b (![pairLeft i.rev, pairRight i.rev] j));
    b.cDualBasis (pairRight i) u,
      b.cDualBasis (pairRight i) (b (![pairLeft i.rev, pairRight i.rev] j))] = 0
  rw [Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;> simp [pairLeft, pairRight, Module.Basis.cDualBasis_apply_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_deriv_congr {f h : M → ℝ} {y : M}
    (heq : f =ᶠ[𝓝 y] h) : mvfderiv I f y = mvfderiv I h y := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

private theorem radial_wedge_complementary
    (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (y : M), y ∈ U → ∀ (X : TangentSpace I y) (i : Fin 6),
        ((LeviCivita g).alternating 2
          (radialTransportAlternatingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y X)
          ![radialTransportSection g p (b (pairLeft i.rev)) y,
            radialTransportSection g p (b (pairRight i.rev)) y] = 0 := by
  classical
  obtain ⟨V, hV, hpV, hVD, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  choose W hWp hWD hWs using fun i => radialTransportSection_contMDiffOn g p (b i)
  let U := V ∩ interior (⋂ i : Fin 4, W i)
  have hU : IsOpen U := hV.inter isOpen_interior
  have hpU : p ∈ U := ⟨hpV, mem_interior_iff_mem_nhds.mpr (iInter_mem.mpr hWp)⟩
  have hUD : U ⊆ radialTransportSectionDomain g p := fun y hy => hVD hy.1
  have hUi (i) : U ⊆ W i := fun y hy => mem_iInter.mp (interior_subset hy.2) i
  refine ⟨U, hU, hpU, hUD, ?_⟩
  intro y hy X i
  let a := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let c : Fin 2 → TangentSpace I p := ![b (pairLeft i.rev), b (pairRight i.rev)]
  let Y : Fin 2 → ∀ z : M, TangentSpace I z := fun j => radialTransportSection g p (c j)
  have hY (j) : ContMDiffAt I I.tangent ∞ (T% (Y j)) y := by
    fin_cases j
    · exact (hWs (pairLeft i.rev)).contMDiffAt (mem_of_superset (hU.mem_nhds hy) (hUi _))
    · exact (hWs (pairRight i.rev)).contMDiffAt (mem_of_superset (hU.mem_nhds hy) (hUi _))
  have ha := (hforms 2 a).contMDiffAt (hV.mem_nhds hy.1)
  have heval : (fun z => radialTransportAlternatingSection g p a z (fun j => Y j z))
      =ᶠ[𝓝 y] fun _ => a c := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact radialTransportAlternatingSection_apply_radial g p z a (hUD hz) c
  have hd := (LeviCivita g).alternating_apply_of_mdifferentiableAt 2 Y
    (ha.mdifferentiableAt (by simp)) (fun j => (hY j).mdifferentiableAt (by simp)) X
  rw [scalar_deriv_congr heval, mvfderiv_const, zero_apply, zero_sub] at hd
  have hright (j : Fin 2) (u : TangentSpace I y) :
      radialTransportAlternatingSection g p a y ![u, Y j y] = 0 := by
    unfold radialTransportAlternatingSection
    rw [dite_eq_left (hUD hy)]
    change a ![radialTransportInverseAt g p y (hUD hy) u,
      radialTransportInverseAt g p y (hUD hy) (radialTransportSection g p (c j) y)] = 0
    erw [radialTransportInverseAt_left_inverse]
    convert wedge_complement_right b i j (radialTransportInverseAt g p y (hUD hy) u) using 1
    fin_cases j <;> rfl
  have hslot (j : Fin 2) : radialTransportAlternatingSection g p a y
      (Function.update (fun k => Y k y) j (LeviCivita g (Y j) y X)) = 0 := by
    fin_cases j
    · convert hright 1 (LeviCivita g (Y 0) y X) using 1
      congr 1
      funext k
      fin_cases k <;> simp
    · have h := hright 0 (LeviCivita g (Y 1) y X)
      rw [twoForm_swap] at h
      have hz := neg_eq_zero.mp h
      convert hz using 1
      congr 1
      funext k
      fin_cases k <;> simp
  rw [Finset.sum_eq_zero (fun j _ => hslot j), neg_zero] at hd
  convert hd using 1
  congr 1
  funext j
  fin_cases j <;> rfl


omit [I.Boundaryless] in
private theorem star_two_coordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (metricHodgeStarTwoFormEndomorphism g o p a) b =
      let c := twoFormCoordinates a b
      ![c 5, -c 4, c 3, c 2, -c 1, c 0] := by
  let : NormedAddCommGroup (TangentSpace I p) :=
    (tangentMetricData g p).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    (tangentMetricData g p).metric.toInnerProductSpaceOfTopology
  have h := metric_hodgeStar_twoFormCoordinates g o p b hON hpos
    ((exteriorPower.musicalEquiv 2).symm a)
  rw [metricHodgeStarTwoFormEndomorphism_apply]
  unfold twoFormCoordinates at h ⊢
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

private theorem star_radial_pullback
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → TangentSpace I p) :
    metricHodgeStarTwoFormEndomorphism g o y a
        (fun i => radialTransportSection g p (v i) y) =
      metricHodgeStarTwoFormEndomorphism g o p
        (a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) v := by
  let T := (radialTransportLinearMapAt g p y).toContinuousLinearMap
  let A := a.compContinuousLinearMap T
  have hInv (u : TangentSpace I y) : T (radialTransportInverseAt g p y hy u) = u := by
    obtain ⟨w, rfl⟩ := radialTransportLinearMapAt_surjective g p y hy u
    change radialTransportLinearMapAt g p y
      (radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y w)) = _
    rw [radialTransportInverseAt_left_inverse]
  have hA : A.compContinuousLinearMap (radialTransportInverseAt g p y hy) = a := by
    ext w
    change a (fun i => T (radialTransportInverseAt g p y hy (w i))) = a w
    simp only [hInv]
  have h := metricHodgeStarTwoFormEndomorphism_radialTransport g o p y hy A
  rw [hA] at h
  have hv (i : Fin 2) : radialTransportInverseAt g p y hy
      (radialTransportSection g p (v i) y) = v i :=
    radialTransportInverseAt_left_inverse g p y hy (v i)
  have he := congrArg (fun α : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ =>
    α (fun i => radialTransportSection g p (v i) y)) h
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hv] using he

/-- The star-inserted diagonal of the radial wedge frame itself vanishes
throughout the canonical radial domain. -/
theorem metricHodgeStar_radialTwoForm_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
      (radialTransportAlternatingSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y)
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y] = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  let a := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let A := radialTransportAlternatingSection g p a y
  have hA : A.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap = a := by
    ext v
    exact radialTransportAlternatingSection_apply_radial g p y a hy v
  have hs := star_radial_pullback g o p y hy A ![b (pairLeft i), b (pairRight i)]
  rw [hA] at hs
  have hz : twoFormCoordinates a b i.rev = 0 :=
    wedge_complement_right b i 1 (b (pairLeft i.rev))
  have hc := congrFun (star_two_coordinates g o p b hON hpos a) i
  have hzero : metricHodgeStarTwoFormEndomorphism g o p a
      ![b (pairLeft i), b (pairRight i)] = 0 := by
    change twoFormCoordinates (metricHodgeStarTwoFormEndomorphism g o p a) b i = 0
    rw [hc]
    fin_cases i <;> simpa using hz
  convert hs.trans hzero using 1
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The Hodge-star inserted diagonal of the actual radial wedge-frame connection
vanishes. This is a finite fiber contraction on a common radial neighborhood. -/
theorem metricHodgeStar_radialTwoFormConnection_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (y : M), y ∈ U → ∀ (X : TangentSpace I y),
        ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
          ((LeviCivita g).alternating 2
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y X)
          ![radialTransportSection g p (b (pairLeft i)) y,
            radialTransportSection g p (b (pairRight i)) y] = 0 := by
  obtain ⟨U, hU, hpU, hUD, hcomp⟩ := radial_wedge_complementary g p b
  refine ⟨U, hU, hpU, hUD, ?_⟩
  intro y hy X
  apply Finset.sum_eq_zero
  intro i _
  let A := (LeviCivita g).alternating 2
    (radialTransportAlternatingSection g p
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y X
  let B := A.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap
  have hs := star_radial_pullback g o p y (hUD hy) A ![b (pairLeft i), b (pairRight i)]
  have hz : twoFormCoordinates B b i.rev = 0 := by
    change A (fun j => radialTransportSection g p
      (![b (pairLeft i.rev), b (pairRight i.rev)] j) y) = 0
    convert hcomp y hy X i using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  have hc := congrFun (star_two_coordinates g o p b hON hpos B) i
  have hzero : metricHodgeStarTwoFormEndomorphism g o p B
      ![b (pairLeft i), b (pairRight i)] = 0 := by
    change twoFormCoordinates (metricHodgeStarTwoFormEndomorphism g o p B) b i = 0
    rw [hc]
    fin_cases i <;> simpa using hz
  have h := hs.trans hzero
  convert h using 1
  congr 1
  funext j
  fin_cases j <;> rfl

end IndexTheory
