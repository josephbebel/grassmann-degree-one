import GrassmannDegreeOne.BinaryFinite

namespace GrassmannDegreeOne.Binary

abbrev EncodedLine := {rs : PG4Index × PG4Index // rs.1 ≠ rs.2}

def EncodedLine.points (L : EncodedLine) : Finset PG4Index :=
  pg4LinePoints L.1.1 L.1.2

lemma EncodedLine.card (L : EncodedLine) : L.points.card = 3 :=
  pg4_line_card L.2

structure BlockingGeometry : Prop where
  lineAvoidingPoint : ∀ p, ∃ L : EncodedLine, p ∉ L.points
  skewLine : ∀ L : EncodedLine, ∃ M : EncodedLine, Disjoint L.points M.points
  pairLine : ∀ p q, p ≠ q → ∃ L : EncodedLine, p ∈ L.points ∧ q ∈ L.points
  spanLinePoint : ∀ (L : EncodedLine) (p : PG4Index), p ∉ L.points →
    ∃ H : PG4Index, pg4Incident p H = true ∧
      (∀ q ∈ L.points, pg4Incident q H = true) ∧
      ∀ x, pg4Incident x H = true → x ∈ L.points ∨
        ∃ M : EncodedLine, p ∈ M.points ∧ x ∈ M.points ∧
          ∃ q ∈ L.points, q ∈ M.points
  spanPlanePoint : ∀ (H p : PG4Index), pg4Incident p H = false →
    ∀ x, pg4Incident x H = true ∨
      ∃ L : EncodedLine, p ∈ L.points ∧ x ∈ L.points ∧
        ∃ q ∈ L.points, pg4Incident q H = true

private theorem lineAvoidingPoint_certificate :
    ∀ p, ∃ L : EncodedLine, p ∉ L.points := by native_decide
private theorem skewLine_certificate :
    ∀ L : EncodedLine, ∃ M : EncodedLine, Disjoint L.points M.points := by native_decide
private theorem pairLine_certificate :
    ∀ p q, p ≠ q → ∃ L : EncodedLine, p ∈ L.points ∧ q ∈ L.points := by native_decide
private theorem spanLinePoint_certificate :
    ∀ (L : EncodedLine) (p : PG4Index), p ∉ L.points →
      ∃ H : PG4Index, pg4Incident p H = true ∧
        (∀ q ∈ L.points, pg4Incident q H = true) ∧
        ∀ x, pg4Incident x H = true → x ∈ L.points ∨
          ∃ M : EncodedLine, p ∈ M.points ∧ x ∈ M.points ∧
            ∃ q ∈ L.points, q ∈ M.points := by native_decide
private theorem spanPlanePoint_certificate :
    ∀ (H p : PG4Index), pg4Incident p H = false →
      ∀ x, pg4Incident x H = true ∨
        ∃ L : EncodedLine, p ∈ L.points ∧ x ∈ L.points ∧
          ∃ q ∈ L.points, pg4Incident q H = true := by native_decide

def canonicalBlockingGeometry : BlockingGeometry where
  lineAvoidingPoint := lineAvoidingPoint_certificate
  skewLine := skewLine_certificate
  pairLine := pairLine_certificate
  spanLinePoint := spanLinePoint_certificate
  spanPlanePoint := spanPlanePoint_certificate

end GrassmannDegreeOne.Binary
