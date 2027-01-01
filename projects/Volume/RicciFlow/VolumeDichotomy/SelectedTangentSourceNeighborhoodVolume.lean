/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii
import RicciFlow.VolumeDichotomy.SelectedTangentNormalizedSourceRicci

/-! # Ball-volume bounds throughout growing neighborhoods of the prescribed source centers

The source comparison uses nonnegative Ricci curvature and the Bishop volume comparison
in Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM77/tex/chapters/chapter1.tex, `Thm bish vol compr`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q hfull hb z T scale)
  (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)


/-- A single coefficient works for every center within a fixed multiple of the row
length scale of the prescribed basepoint, and for every radius up to that scale.
The tail of the sequence is independent of both center and radius. -/
theorem source_ball_lower_in_growing_neighborhood
    (diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop)
    (ric : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    {p : T.flow.Slice ⟨S.time, S.mem_times none⟩}
    (P : S.SourceCentersWithVolume hint p) :
    ∃ γ > (0 : ℝ), ∀ A : ℝ, 0 ≤ A → ∀ᶠ n in atTop,
      let c : ℝ := scale (S.subseq (P.rows n))
      let g := (S.normalized hint (P.rows n)).model.metric
      ∀ y, riemannianEDistOf g y (P.point n) ≤ ENNReal.ofReal (A * c) →
        ∀ r, 0 < r → r ≤ c → ENNReal.ofReal (γ / (A + 2)^4 * r^4) ≤
          riemannianVolumeMeasure (𝓡 4) _ g (riemannianBallOf g y r) := by
  obtain ⟨γ,hγ,base⟩ := P.ball_volume
  refine ⟨γ,hγ,?_⟩
  intro A hA
  have large := ((diverges.comp S.strict.tendsto_atTop).comp P.strict.tendsto_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [base,large] with n hn hlarge
  let c : ℝ := scale (S.subseq (P.rows n))
  have hc : 1 ≤ c := hlarge
  have pos : 0 < c := zero_lt_one.trans_le hc
  let V := S.normalized hint (P.rows n)
  have hRic := S.normalized_source_ricci_nonnegative hint ric (P.rows n)
  dsimp only
  intro y hy r hr hrC
  let D := A*c + c-1
  have hD : A*c ≤ D := by dsimp [D]; linarith only [hc]
  have dpos : 0 ≤ D := (mul_nonneg hA pos.le).trans hD
  have outer : D+c+1 = (A+2)*c := by dsimp [D]; ring
  have bg := ball_volume_lower_of_reference_ball V.model.metric V.riemannianMetricComplete
    hRic y (P.point n) dpos pos (hy.trans (ENNReal.ofReal_le_ofReal hD)) hr
    (show r ≤ D+c+1 by linarith only [hrC,dpos])
  rw [outer,finrank_euclideanSpace_fin] at bg
  have eqn : γ/(A+2)^4*r^4 = (r/((A+2)*c))^4 * (γ*c^4) := by
    field_simp [pos.ne',show A+2 ≠ 0 by linarith only [hA]]
  rw [eqn, ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul' le_rfl (hn c pos le_rfl)).trans bg

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
