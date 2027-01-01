import IndexTheory.Geometry.UnitSphereConnectionCoordinates
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import IndexTheory.Geometry.UnitSphereCovariantExterior
import IndexTheory.Geometry.AngularNumeratorZero
import IndexTheory.Geometry.UnitSphereVolumeVanishing
import IndexTheory.Integration.MetricVolumeParallel

noncomputable section

open scoped BigOperators

namespace IndexTheory.AngularForm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance {k : ℕ} : NormedAddCommGroup (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E [⋀^Fin k]→L[ℝ] ℝ)

private local instance {k : ℕ} : NormedSpace ℝ (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E [⋀^Fin k]→L[ℝ] ℝ)

private theorem fderiv_parallel_alternating_apply {n : ℕ}
    {A : V → E [⋀^Fin n]→L[ℝ] ℝ} {W : Fin n → V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hW : ∀ i, DifferentiableAt ℝ (W i) x)
    (X : V) (C : E →L[ℝ] E)
    (hparallel : ∀ v, fderiv ℝ A x X v = ∑ i, A x (Function.update v i (C (v i)))) :
    fderiv ℝ (fun y => A y (fun i => W i y)) x X =
      ∑ i, A x (Function.update (fun j => W j x) i
        (fderiv ℝ (W i) x X + C (W i x))) := by
  rw [fderiv_continuousAlternatingMap_apply_apply hA hW X, hparallel,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(A x).map_update_add]
  ring

private theorem volume_four_derivative
    {A : V → E [⋀^Fin 4]→L[ℝ] ℝ} {s : V → E} {η : V → V →L[ℝ] E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : DifferentiableAt ℝ s x)
    (hη : DifferentiableAt ℝ η x) (C : V →L[ℝ] E →L[ℝ] E)
    (hparallel : ∀ X v, fderiv ℝ A x X v =
      ∑ i, A x (Function.update v i (C X (v i))))
    (hsCov : ∀ X, η x X = fderiv ℝ s x X + C X (s x)) (X Y Z T : V) :
    let D := fun U W => fderiv ℝ (fun y => η y W) x U + C U (η x W)
    fderiv ℝ (fun y => A y ![s y, η y Y, η y Z, η y T]) x X =
      A x ![η x X, η x Y, η x Z, η x T] +
      A x ![s x, D X Y, η x Z, η x T] +
      A x ![s x, η x Y, D X Z, η x T] +
      A x ![s x, η x Y, η x Z, D X T] := by
  intro D
  let W : Fin 4 → V → E := ![s, fun y => η y Y, fun y => η y Z, fun y => η y T]
  have hW : ∀ i, DifferentiableAt ℝ (W i) x := by
    intro i
    fin_cases i
    · exact hs
    · exact hη.clm_apply (differentiableAt_const Y)
    · exact hη.clm_apply (differentiableAt_const Z)
    · exact hη.clm_apply (differentiableAt_const T)
  have h := fderiv_parallel_alternating_apply hA hW X (C X) (hparallel X)
  have hWeval (y : V) : (fun i => W i y) = ![s y, η y Y, η y Z, η y T] := by
    funext i
    fin_cases i <;> rfl
  simp only [hWeval, Fin.sum_univ_four] at h
  have hupdate0 : Function.update ![s x, η x Y, η x Z, η x T] (0 : Fin 4)
      (fderiv ℝ (W 0) x X + C X (W 0 x)) = ![η x X, η x Y, η x Z, η x T] := by
    rw [hsCov X]
    funext i
    fin_cases i <;> rfl
  have hupdate1 : Function.update ![s x, η x Y, η x Z, η x T] (1 : Fin 4)
      (fderiv ℝ (W 1) x X + C X (W 1 x)) = ![s x, D X Y, η x Z, η x T] := by
    funext i
    fin_cases i <;> rfl
  have hupdate2 : Function.update ![s x, η x Y, η x Z, η x T] (2 : Fin 4)
      (fderiv ℝ (W 2) x X + C X (W 2 x)) = ![s x, η x Y, D X Z, η x T] := by
    funext i
    fin_cases i <;> rfl
  have hupdate3 : Function.update ![s x, η x Y, η x Z, η x T] (3 : Fin 4)
      (fderiv ℝ (W 3) x X + C X (W 3 x)) = ![s x, η x Y, η x Z, D X T] := by
    funext i
    fin_cases i <;> rfl
  rwa [hupdate0, hupdate1, hupdate2, hupdate3] at h

private theorem volume_slot_sub (A : E [⋀^Fin 4]→L[ℝ] ℝ) (u a b c d : E) :
    A ![u, a - b, c, d] = A ![u, a, c, d] - A ![u, b, c, d] := by
  have hu (w : E) : Function.update ![u, 0, c, d] (1 : Fin 4) w = ![u, w, c, d] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using A.map_update_sub ![u, 0, c, d] (1 : Fin 4) a b

private theorem volume_swap_first (A : E [⋀^Fin 4]→L[ℝ] ℝ) (a b c d : E) :
    A ![b, a, c, d] = -A ![a, b, c, d] := by
  have h := A.map_swap (v := ![a, b, c, d]) (i := 0) (j := 1) (by decide)
  have hv : ![a, b, c, d] ∘ Equiv.swap (0 : Fin 4) 1 = ![b, a, c, d] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

private theorem volume_swap_middle (A : E [⋀^Fin 4]→L[ℝ] ℝ) (a b c d : E) :
    A ![a, c, b, d] = -A ![a, b, c, d] := by
  have h := A.map_swap (v := ![a, b, c, d]) (i := 1) (j := 2) (by decide)
  have hv : ![a, b, c, d] ∘ Equiv.swap (1 : Fin 4) 2 = ![a, c, b, d] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

private theorem volume_swap_last (A : E [⋀^Fin 4]→L[ℝ] ℝ) (a b c d : E) :
    A ![a, b, d, c] = -A ![a, b, c, d] := by
  have h := A.map_swap (v := ![a, b, c, d]) (i := 2) (j := 3) (by decide)
  have hv : ![a, b, c, d] ∘ Equiv.swap (2 : Fin 4) 3 = ![a, b, d, c] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

private theorem extDeriv_volume_contraction
    {A : V → E [⋀^Fin 4]→L[ℝ] ℝ} {s : V → E} {η : V → V →L[ℝ] E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : DifferentiableAt ℝ s x)
    (hη : DifferentiableAt ℝ η x) (C : V →L[ℝ] E →L[ℝ] E)
    (hparallel : ∀ X v, fderiv ℝ A x X v =
      ∑ i, A x (Function.update v i (C X (v i))))
    (hsCov : ∀ X, η x X = fderiv ℝ s x X + C X (s x)) (X Y Z T : V) :
    let D := fun U W => fderiv ℝ (fun y => η y W) x U + C U (η x W)
    let K := fun U W => D U W - D W U
    extDeriv (fun y => ((A y).curryLeft (s y)).compContinuousLinearMap (η y)) x ![X,Y,Z,T] =
      4 * A x ![η x X, η x Y, η x Z, η x T] +
      A x ![s x, K X Y, η x Z, η x T] -
      A x ![s x, K X Z, η x Y, η x T] +
      A x ![s x, K X T, η x Y, η x Z] +
      A x ![s x, K Y Z, η x X, η x T] -
      A x ![s x, K Y T, η x X, η x Z] +
      A x ![s x, K Z T, η x X, η x Y] := by
  intro D K
  let B := fun y => ((A y).curryLeft (s y)).compContinuousLinearMap (η y)
  let curryL : (E [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (E [⋀^Fin 3]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 3)).toContinuousLinearMap
  have hcurried : DifferentiableAt ℝ (fun y => curryL (A y)) x :=
    curryL.differentiableAt.comp x hA
  have hcur : DifferentiableAt ℝ (fun y => (A y).curryLeft (s y)) x :=
    hcurried.clm_apply hs
  have hB : DifferentiableAt ℝ B x :=
    hcur.continuousAlternatingMapCompContinuousLinearMap hη
  have hcalc : extDeriv B x ![X,Y,Z,T] =
      fderiv ℝ (fun y => A y ![s y, η y Y, η y Z, η y T]) x X -
      fderiv ℝ (fun y => A y ![s y, η y X, η y Z, η y T]) x Y +
      fderiv ℝ (fun y => A y ![s y, η y X, η y Y, η y T]) x Z -
      fderiv ℝ (fun y => A y ![s y, η y X, η y Y, η y Z]) x T := by
    rw [extDeriv_apply hB]
    change (∑ i : Fin 4, (-1 : ℤ) ^ i.val •
      fderiv ℝ (fun y => B y (i.removeNth ![X,Y,Z,T])) x (![X,Y,Z,T] i)) = _
    rw [Fin.sum_univ_four]
    have hb0 (y : V) : B y ((0 : Fin 4).removeNth ![X,Y,Z,T]) =
        A y ![s y,η y Y,η y Z,η y T] := by
      change A y (Matrix.vecCons (s y) _) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hb1 (y : V) : B y ((1 : Fin 4).removeNth ![X,Y,Z,T]) =
        A y ![s y,η y X,η y Z,η y T] := by
      change A y (Matrix.vecCons (s y) _) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hb2 (y : V) : B y ((2 : Fin 4).removeNth ![X,Y,Z,T]) =
        A y ![s y,η y X,η y Y,η y T] := by
      change A y (Matrix.vecCons (s y) _) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hb3 (y : V) : B y ((3 : Fin 4).removeNth ![X,Y,Z,T]) =
        A y ![s y,η y X,η y Y,η y Z] := by
      change A y (Matrix.vecCons (s y) _) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    simp only [hb0,hb1,hb2,hb3]
    norm_num [sub_eq_add_neg]
  rw [hcalc]
  simp only [volume_four_derivative hA hs hη C hparallel hsCov]
  have hfirst1 := volume_swap_first (A x) (η x X) (η x Y) (η x Z) (η x T)
  have hfirst2 : A x ![η x Z,η x X,η x Y,η x T] =
      A x ![η x X,η x Y,η x Z,η x T] := by
    rw [volume_swap_first (A x) (η x X) (η x Z) (η x Y) (η x T),
      volume_swap_middle (A x) (η x X) (η x Y) (η x Z) (η x T), neg_neg]
  have hfirst3 : A x ![η x T,η x X,η x Y,η x Z] =
      -A x ![η x X,η x Y,η x Z,η x T] := by
    rw [volume_swap_first (A x) (η x X) (η x T) (η x Y) (η x Z),
      volume_swap_middle (A x) (η x X) (η x Y) (η x T) (η x Z),
      volume_swap_last (A x) (η x X) (η x Y) (η x Z) (η x T), neg_neg]
  have hmid (U W P Q : V) : A x ![s x, η x P, D U W, η x Q] =
      -A x ![s x, D U W, η x P, η x Q] :=
    volume_swap_middle (A x) (s x) (D U W) (η x P) (η x Q)
  have hlast (U W P Q : V) : A x ![s x, η x P, η x Q, D U W] =
      A x ![s x, D U W, η x P, η x Q] := by
    rw [volume_swap_last (A x) (s x) (η x P) (D U W) (η x Q),
      volume_swap_middle (A x) (s x) (D U W) (η x P) (η x Q), neg_neg]
  change _ = 4 * _ + A x ![s x, D X Y - D Y X, η x Z, η x T] -
      A x ![s x, D X Z - D Z X, η x Y, η x T] +
      A x ![s x, D X T - D T X, η x Y, η x Z] +
      A x ![s x, D Y Z - D Z Y, η x X, η x T] -
      A x ![s x, D Y T - D T Y, η x X, η x Z] +
      A x ![s x, D Z T - D T Z, η x X, η x Y]
  simp only [volume_slot_sub]
  rw [hfirst1, hfirst2, hfirst3]
  rw [hmid X Z Y T, hlast X T Y Z, hmid Y Z X T, hlast Y T X Z,
    hmid Z Y X T, hlast Z T X Y, hmid T Y X Z, hlast T Z X Y]
  ring

end IndexTheory.AngularForm

noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

private local instance : NormedAddCommGroup (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedSpace ℝ (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)

variable [Nontrivial E]

private def volumeCoefficients (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (a : M) (y : E) : E [⋀^Fin 4]→L[ℝ] ℝ :=
  (trivializationAt (E [⋀^Fin 4]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 4) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) a
      ⟨(extChartAt I a).symm y, metricVolumeForm g o ((extChartAt I a).symm y)⟩).2

private theorem sphere_volumeCoefficients_parallel (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g) :
    let A := volumeCoefficients g o (base p)
    let F := projectionChart g p
    let z := extChartAt SModel p p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    DifferentiableAt ℝ (A ∘ F) z ∧
      ∀ X v, fderiv ℝ (A ∘ F) z X v =
        ∑ i, A (F z) (Function.update v i (C z X (v i))) := by
  intro A F z C
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  have hF := ((contDiffAt_projectionChart_and_tautologicalSectionChart g p).1).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ A (F z) := by
    rw [hFz]
    exact ((DifferentialGeometry.DifferentialForm.localRep_contDiffOn
      (metricVolumeForm g o) (base p)).contDiffAt
        ((isOpen_extChartAt_target (I := I) (base p)).mem_nhds
          (mem_extChartAt_target (I := I) (base p)))).differentiableAt (by simp)
  refine ⟨hA.comp z hF, ?_⟩
  intro X v
  rw [fderiv_comp z hA hF]
  change fderiv ℝ A (F z) (fderiv ℝ F z X) v = _
  have h := metricVolumeForm_localRep_fderiv g o (base p) (fderiv ℝ F z X) v
  change fderiv ℝ A (extChartAt I (base p) (base p)) (fderiv ℝ F z X) v = _ at h
  rw [← hFz] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  change DifferentialGeometry.Geometry.Riemannian.Geodesic.chartChristoffelContraction
      g (base p) (fderiv ℝ F z X) (v i) (F z) =
    leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z X) (v i)
  exact (leviCivitaConnectionFormInChart_apply g (base p)
    (by rw [hFz]; exact mem_extChartAt_target (base p)) _ _).symm

omit [T2Space M] [Nontrivial E] in
private theorem sphere_chart_inverse_tangent (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) {z : SFiber} (hz : z ∈ (extChartAt SModel p).target)
    (X : SFiber) :
    (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ
        ((extChartAt SModel p).symm z) X =
      mfderiv SModel SModel (extChartAt SModel p).symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X) := by
  have hq : (extChartAt SModel p).symm z ∈ (chartAt SFiber p).source := by
    simpa only [extChartAt_source] using (extChartAt SModel p).map_target hz
  rw [TangentBundle.symmL_trivializationAt hq, ModelWithCorners.range_eq_univ,
    mfderivWithin_univ, (extChartAt SModel p).right_inv hz]
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem volumeCoefficients_trivialized_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a x : M} (hx : x ∈ (extChartAt I a).source)
    (v : Fin 4 → TangentSpace I x) :
    volumeCoefficients g o a (extChartAt I a x)
      (fun i => trivToE (I := I) a x (v i)) = metricVolumeFormAt g o x v := by
  have he : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hx
  unfold volumeCoefficients
  rw [(extChartAt I a).left_inv hx,
    DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply, metricVolumeForm_apply]
  change metricVolumeFormAt g o x
    (fun i => (trivializationAt E (TangentSpace I) a).symmL ℝ x
      ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x (v i))) = _
  congr 1
  funext i
  exact (trivializationAt E (TangentSpace I) a).symmL_continuousLinearMapAt he (v i)

private def zeroNumeratorCoefficients (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g) (z : SFiber) :
    SFiber [⋀^Fin 3]→L[ℝ] ℝ :=
  (trivializationAt (SFiber [⋀^Fin 3]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 3) SFiber (TangentSpace SModel)
      ℝ (Bundle.Trivial (MetricUnitTangent g) ℝ)) p
      ⟨(extChartAt SModel p).symm z, zeroNumerator g o ((extChartAt SModel p).symm z)⟩).2

private theorem zeroNumeratorCoefficients_eventually
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) :
    zeroNumeratorCoefficients g o p =ᶠ[𝓝 (extChartAt SModel p p)]
      fun z => (6 : ℝ) •
        ((volumeCoefficients g o (base p) (projectionChart g p z)).curryLeft
          (tautologicalSectionChart g p z)).compContinuousLinearMap
            (tautologicalCovariantDerivativeChart g p z) := by
  let q := (extChartAt SModel p).symm
  let z₀ := extChartAt SModel p p
  have hq0 : q z₀ = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hq : ContinuousAt q z₀ := (continuousAt_extChartAt_symm' (I := SModel)
    (mem_extChartAt_source p))
  have hbase : ContinuousAt (fun z => base (q z)) z₀ :=
    (projection g).contMDiff.continuous.continuousAt.comp hq
  have hnear := hbase.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (base p)).mem_nhds
      (by rw [hq0]; exact mem_extChartAt_source (base p)))
  filter_upwards [(isOpen_extChartAt_target (I := SModel) p).mem_nhds
    (mem_extChartAt_target p), hnear] with z hz hb
  ext v
  rw [zeroNumeratorCoefficients,
    DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  change zeroNumerator g o (q z)
    (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ (q z) (v i)) = _
  rw [zeroNumerator_apply]
  change (6 : ℝ) * _ = (6 : ℝ) * _
  congr 1
  change _ = volumeCoefficients g o (base p) (projectionChart g p z)
    (Matrix.vecCons (tautologicalSectionChart g p z)
      (fun i => tautologicalCovariantDerivativeChart g p z (v i)))
  have hθ (i : Fin 3) : tautologicalCovariantDerivativeChart g p z (v i) =
      trivToE (I := I) (base p) (base (q z))
        (tautologicalCovariantDerivative g (q z)
          ((trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ (q z) (v i))) := by
    rw [sphere_chart_inverse_tangent g p hz]
    exact tautologicalCovariantDerivativeChart_apply g p hz (v i)
  have hv : Matrix.vecCons (tautologicalSectionChart g p z)
      (fun i => tautologicalCovariantDerivativeChart g p z (v i)) =
    fun i => trivToE (I := I) (base p) (base (q z))
      (Matrix.vecCons (vec (q z))
        (fun j => tautologicalCovariantDerivative g (q z)
          ((trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ (q z) (v j))) i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hθ j
  rw [hv]
  exact (volumeCoefficients_trivialized_apply g o hb _).symm

omit [I.Boundaryless] [T2Space M] in
private theorem volumeCoefficients_center_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (a : M) (v : Fin 4 → TangentSpace I a) :
    volumeCoefficients g o a (extChartAt I a a) v = metricVolumeFormAt g o a v := by
  have h := volumeCoefficients_trivialized_apply g o (mem_extChartAt_source a) v
  simpa only [trivToE_self_apply, centeredChartTangentEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_apply] using h

omit [Nontrivial E] in
private theorem sphere_chart_center_apply (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (X : TangentSpace SModel p) :
    tautologicalCovariantDerivativeChart g p (extChartAt SModel p p) X =
      tautologicalCovariantDerivative g p X := by
  have h := tautologicalCovariantDerivativeChart_apply g p (mem_extChartAt_target p) X
  erw [← sphere_chart_inverse_tangent g p (mem_extChartAt_target p) X] at h
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)] at h
  have he : (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p X =
      (centeredChartTangentEquiv (I := SModel) p).symm X := by
    exact (congrFun ((trivializationAt SFiber (TangentSpace SModel) p).symm_continuousLinearEquivAt_eq
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)) X).symm
  have he' : (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p X = X :=
    he.trans (centeredChartTangentEquiv_symm_apply (I := SModel) p X)
  erw [he'] at h
  have ht : trivToE (I := I) (base p) (base p)
      (tautologicalCovariantDerivative g p X) = tautologicalCovariantDerivative g p X := by
    let W : TangentSpace I (base p) := tautologicalCovariantDerivative g p X
    change trivToE (I := I) (base p) (base p) W = W
    rw [trivToE_self_apply, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact h.trans ht

omit [Nontrivial E] in
private theorem zeroNumerator_exteriorDerivative_local
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X : Fin 4 → TangentSpace SModel p) :
    DifferentialForm.exteriorDerivative (zeroNumerator g o) p X =
      extDeriv (zeroNumeratorCoefficients g o p) (extChartAt SModel p p) X := by
  have h := congrArg (fun L : SFiber [⋀^Fin 4]→L[ℝ] ℝ => L X)
    (DifferentialForm.exteriorDerivative_localRepresentation (zeroNumerator g o)
      (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint)
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at h
  have he (U : SFiber) : (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U =
      (centeredChartTangentEquiv (I := SModel) p).symm U := by
    exact (congrFun ((trivializationAt SFiber (TangentSpace SModel) p).symm_continuousLinearEquivAt_eq
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)) U).symm
  change DifferentialForm.exteriorDerivativeAtInterior (zeroNumerator g o) p _
    (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) =
      extDeriv (zeroNumeratorCoefficients g o p) (extChartAt SModel p p) X at h
  have hvec : (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) = X := by
    funext i
    exact (he (X i)).trans (centeredChartTangentEquiv_symm_apply (I := SModel) p (X i))
  rw [hvec] at h
  exact h

omit [Nontrivial E] in
/-- The exterior derivative of the constructed first angular numerator is the
alternating curvature contraction, with the actual Levi–Civita curvature and
the actual tautological covariant derivative. -/
theorem exteriorDerivative_zeroNumerator_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X Y Z T : TangentSpace SModel p) :
    let θ := tautologicalCovariantDerivative g p
    let R := fun U W => riemannOp (cov := LeviCivita g) (base p)
      (mfderiv SModel I (projection g) p U) (mfderiv SModel I (projection g) p W) (vec p)
    let v := metricVolumeFormAt g o (base p)
    DifferentialForm.exteriorDerivative (zeroNumerator g o) p ![X,Y,Z,T] =
      6 * (v ![vec p, R X Y, θ Z, θ T] - v ![vec p, R X Z, θ Y, θ T] +
        v ![vec p, R X T, θ Y, θ Z] + v ![vec p, R Y Z, θ X, θ T] -
        v ![vec p, R Y T, θ X, θ Z] + v ![vec p, R Z T, θ X, θ Y]) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  intro θ R v
  let z := extChartAt SModel p p
  let F := projectionChart g p
  let A := volumeCoefficients g o (base p) ∘ F
  let s := tautologicalSectionChart g p
  let η := tautologicalCovariantDerivativeChart g p
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
  let D := fun U W => fderiv ℝ (fun y => η y W) z U + C z U (η z W)
  let K := fun U W => D U W - D W U
  let B := fun y => ((A y).curryLeft (s y)).compContinuousLinearMap (η y)
  obtain ⟨hA, hparallel⟩ := sphere_volumeCoefficients_parallel g o p
  have hs := ((contDiffAt_projectionChart_and_tautologicalSectionChart g p).2).differentiableAt (by norm_num)
  have hη := differentiableAt_tautologicalCovariantDerivativeChart g p
  have hsCov (U : SFiber) : η z U = fderiv ℝ s z U + C z U (s z) := by
    have h := congrArg (fun L => L U) (tautologicalCovariantDerivativeChart_eventuallyEq g p).self_of_nhds
    exact h
  have hcalc := extDeriv_volume_contraction hA hs hη (C z) hparallel hsCov X Y Z T
  change extDeriv B z ![X,Y,Z,T] =
      4 * A z ![η z X, η z Y, η z Z, η z T] +
      A z ![s z, K X Y, η z Z, η z T] - A z ![s z, K X Z, η z Y, η z T] +
      A z ![s z, K X T, η z Y, η z Z] + A z ![s z, K Y Z, η z X, η z T] -
      A z ![s z, K Y T, η z X, η z Z] + A z ![s z, K Z T, η z X, η z Y] at hcalc
  have hK (U W : SFiber) : K U W = R U W := by
    have h := tautologicalCovariantDerivativeChart_curvature g p U W
    have hh : K U W = connectionFormExteriorDerivative C η z U W := by
      change (_ + _) - (_ + _) = _ - _ + _ - _
      abel
    rw [hh]
    simp only [centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply,
      centeredChartTangentEquiv_symm_apply] at h
    change connectionFormExteriorDerivative C η z U W = R U W at h
    exact h
  have hAz (w : Fin 4 → E) : A z w = v w := by
    change volumeCoefficients g o (base p)
      (extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p)))) w = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
    exact volumeCoefficients_center_apply g o (base p) w
  have hsz : s z = vec p := by
    change trivToE (I := I) (base p) _ _ = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p), trivToE_self_apply,
      centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply]
  have hηz (U : SFiber) : η z U = θ U := sphere_chart_center_apply g p U
  simp only [hAz, hsz] at hcalc
  erw [hηz X, hηz Y, hηz Z, hηz T, hK X Y, hK X Z, hK X T,
    hK Y Z, hK Y T, hK Z T] at hcalc
  have hz : v ![θ X, θ Y, θ Z, θ T] = 0 := by
    have h := metricVolume_tautologicalCovariantDerivative_eq_zero g o p ![X,Y,Z,T]
    change v (fun i => θ (![X,Y,Z,T] i)) = 0 at h
    have hv : (fun i => θ (![X,Y,Z,T] i)) = ![θ X, θ Y, θ Z, θ T] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv] at h
  erw [hz, mul_zero, zero_add] at hcalc
  rw [zeroNumerator_exteriorDerivative_local,
    (zeroNumeratorCoefficients_eventually g o p).extDeriv_eq]
  have hext := congrArg (fun L : SFiber [⋀^Fin 4]→L[ℝ] ℝ => L ![X,Y,Z,T])
    (extDeriv_smul (x := z) (6 : ℝ) B)
  exact hext.trans (congrArg (fun r : ℝ => 6 * r) hcalc)

end IndexTheory.AngularForm
