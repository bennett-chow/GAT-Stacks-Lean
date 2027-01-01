import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Uniqueness
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

/-!
# The metric and the torsion determine a covariant derivative

With Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. The uniqueness result
compares the values on each section differentiable at the point.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace MetricAndTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}
  {D L : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {X Y Z : ∀ p : M, TangentSpace I p} {p : M}

theorem torsion_formula (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    D.torsion p (X p) (Y p) =
      D Y p (X p) - D X p (Y p) - VectorField.mlieBracket I X Y p :=
  D.torsion_apply hX hY

theorem torsion_skew (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (v w : TangentSpace I p) : D.torsion p v w = -D.torsion p w v :=
  D.torsion_antisymm v w

theorem torsion_change (D L : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    D.torsion p (X p) (Y p) - L.torsion p (X p) (Y p) =
      (D Y p (X p) - L Y p (X p)) - (D X p (Y p) - L X p (Y p)) := by
  rw [torsion_formula D hX hY, torsion_formula L hX hY]
  abel

theorem same_torsion (D L : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    D.torsion p (X p) (Y p) = L.torsion p (X p) (Y p) ↔
      D Y p (X p) - L Y p (X p) = D X p (Y p) - L X p (Y p) := by
  rw [← sub_eq_zero, torsion_change D L hX hY, sub_eq_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem metric_rule (h : IsMetricCompatible D g)
    (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p v =
      g.inner p (D Y p v) (Z p) + g.inner p (Y p) (D Z p v) :=
  h.apply hY hZ v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem skew_difference (hD : IsMetricCompatible D g) (hL : IsMetricCompatible L g)
    (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) (v : TangentSpace I p) :
    g.inner p (D Y p v - L Y p v) (Z p) +
      g.inner p (Y p) (D Z p v - L Z p v) = 0 := by
  simp only [map_sub, sub_apply]
  have e := (metric_rule hD hY hZ v).symm.trans (metric_rule hL hY hZ v)
  rw [sub_add_sub_comm, e, sub_self]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem metric_of_skew (hL : IsMetricCompatible L g)
    (h : ∀ {p : M} (Y Z : ∀ q : M, TangentSpace I q),
      MDiffAt (T% Y) p → MDiffAt (T% Z) p → ∀ v : TangentSpace I p,
      g.inner p (D Y p v - L Y p v) (Z p) +
        g.inner p (Y p) (D Z p v - L Z p v) = 0) : IsMetricCompatible D g := by
  intro Y Z p hY hZ _ v
  have hs := h Y Z hY hZ v
  simp only [map_sub, sub_apply] at hs
  change _ = g.inner p (D Y p v) (Z p) + g.inner p (Y p) (D Z p v)
  rw [sub_add_sub_comm, sub_eq_zero] at hs
  exact (metric_rule hL hY hZ v).trans hs.symm

theorem metric_with_torsion (hD : IsMetricCompatible D g)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) :
    2 * g.inner p (D Y p (X p)) (Z p) =
      koszulScalar g X Y Z p
      - g.inner p (X p) (D.torsion p (Y p) (Z p))
      + g.inner p (Y p) (D.torsion p (Z p) (X p))
      + g.inner p (Z p) (D.torsion p (X p) (Y p)) := by
  unfold koszulScalar directionalDerivAlong
  rw [hD.mvfderiv_inner (X p) hY hZ, hD.mvfderiv_inner (Y p) hZ hX,
    hD.mvfderiv_inner (Z p) hX hY, torsion_formula D hY hZ, torsion_formula D hZ hX,
    torsion_formula D hX hY]
  simp only [map_sub]
  rw [g.symm p (D Z p (Y p)) (X p), g.symm p (D X p (Z p)) (Y p),
    g.symm p (D Y p (X p)) (Z p)]
  ring

theorem unique_with_torsion (hD : IsMetricCompatible D g) (hL : IsMetricCompatible L g)
    (hT : D.torsion p = L.torsion p)
    (hY : MDiffAt (T% Y) p) (v : TangentSpace I p) : D Y p v = L Y p v := by
  let X := tangentConstAt (I := I) p v
  have hX : MDiffAt (T% X) p := mdifferentiableAt_tangentConstAt_self p v
  have hx : X p = v := tangentConstAt_self p v
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  let Z := tangentConstAt (I := I) p w
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_tangentConstAt_self p w
  have hz : Z p = w := tangentConstAt_self p w
  have a := metric_with_torsion hD hX hY hZ
  have b := metric_with_torsion hL hX hY hZ
  rw [hT] at a
  have e := a.trans b.symm
  rw [hx, hz] at e
  linarith only [e]

theorem koszul (h : IsLeviCivita D g)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) :
    2 * g.inner p (D Y p (X p)) (Z p) = koszulScalar g X Y Z p := by
  have ht : D.torsion p = 0 := h.2 p
  rw [metric_with_torsion h.1 hX hY hZ, ht]
  simp

theorem no_brackets (h : IsLeviCivita D g)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p)
    (hxy : VectorField.mlieBracket I X Y p = 0)
    (hyz : VectorField.mlieBracket I Y Z p = 0)
    (hzx : VectorField.mlieBracket I Z X p = 0) :
    2 * g.inner p (D Y p (X p)) (Z p) =
      directionalDerivAlong X (fun q => g.inner q (Y q) (Z q)) p +
      directionalDerivAlong Y (fun q => g.inner q (Z q) (X q)) p -
      directionalDerivAlong Z (fun q => g.inner q (X q) (Y q)) p := by
  rw [koszul h hX hY hZ]
  simp [koszulScalar, hxy, hyz, hzx]

theorem stationary_pairings (h : IsLeviCivita D g)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p)
    (a : directionalDerivAlong X (fun q => g.inner q (Y q) (Z q)) p = 0)
    (b : directionalDerivAlong Y (fun q => g.inner q (Z q) (X q)) p = 0)
    (c : directionalDerivAlong Z (fun q => g.inner q (X q) (Y q)) p = 0) :
    2 * g.inner p (D Y p (X p)) (Z p) =
      -g.inner p (X p) (VectorField.mlieBracket I Y Z p) +
      g.inner p (Y p) (VectorField.mlieBracket I Z X p) +
      g.inner p (Z p) (VectorField.mlieBracket I X Y p) := by
  rw [koszul h hX hY hZ]
  simp [koszulScalar, a, b, c]

theorem unique (hD : IsLeviCivita D g) (hL : IsLeviCivita L g)
    (hY : MDiffAt (T% Y) p) : D Y p = L Y p := by
  ext v
  exact unique_with_torsion hD.1 hL.1
    ((show D.torsion p = 0 from hD.2 p).trans (show L.torsion p = 0 from hL.2 p).symm) hY v

theorem canonical (g : SmoothRiemannianMetric I M) :
    IsLeviCivita (leviCivitaConnectionOfMetric g) g :=
  leviCivitaConnectionOfMetric_isLeviCivita g

theorem regularity (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnectionOfMetric g) ∞ :=
  leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g

theorem fundamental (g : SmoothRiemannianMetric I M) :
    ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ ∧ IsLeviCivita D g ∧
      ∀ L : CovariantDerivative I E (TangentSpace I : M → Type _),
        IsLeviCivita L g → ∀ (p : M) (Y : ∀ q : M, TangentSpace I q),
          MDiffAt (T% Y) p → L Y p = D Y p :=
  ⟨_, regularity g, canonical g, fun _ h _ _ hY => unique h (canonical g) hY⟩

end MetricAndTorsion
