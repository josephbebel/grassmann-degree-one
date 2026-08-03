import GrassmannDegreeOne.BinaryFinite

namespace GrassmannDegreeOne.Binary

abbrev EncodedLine := {rs : PG4Index × PG4Index // rs.1 ≠ rs.2}

def EncodedLine.points (L : EncodedLine) : Finset PG4Index :=
  pg4LinePoints L.1.1 L.1.2

lemma EncodedLine.card (L : EncodedLine) : L.points.card = 3 :=
  pg4_line_card L.2

/-- Numeric code used to choose one of the six ordered pairs of planes which
encode the same geometric line. -/
def EncodedLine.pairCode (L : EncodedLine) : Nat :=
  L.1.1.val * 15 + L.1.2.val

def EncodedLine.IsCanonical (L : EncodedLine) : Prop :=
  ∀ M : EncodedLine, M.points = L.points → L.pairCode ≤ M.pairCode

instance (L : EncodedLine) : Decidable L.IsCanonical := by
  unfold EncodedLine.IsCanonical
  infer_instance

/-- The 35 geometric lines, rather than the 210 ordered pairs of distinct
planes used conveniently by incidence witnesses. -/
abbrev CanonicalEncodedLine := {L : EncodedLine // L.IsCanonical}

def CanonicalEncodedLine.points (L : CanonicalEncodedLine) : Finset PG4Index :=
  L.1.points

lemma CanonicalEncodedLine.card (L : CanonicalEncodedLine) : L.points.card = 3 :=
  L.1.card

/-- Small certificate that canonicalization removes exactly the sixfold
redundancy of the ordered-pair encoding. -/
theorem canonicalEncodedLine_fintypeCard : Fintype.card CanonicalEncodedLine = 35 := by
  native_decide

theorem canonicalEncodedLine_natCard : Nat.card CanonicalEncodedLine = 35 := by
  rw [Nat.card_eq_fintype_card]
  exact canonicalEncodedLine_fintypeCard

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

theorem encoded_line_meets_plane (L : EncodedLine) (H : PG4Index) :
    ∃ p ∈ L.points, pg4Incident p H = true := by
  exact line_meets_plane L.1.1 L.1.2 H L.2

theorem encoded_line_in_plane_of_pair (L : EncodedLine) (H p q : PG4Index)
    (hpq : p ≠ q) (hpL : p ∈ L.points) (hqL : q ∈ L.points)
    (hpH : pg4Incident p H = true) (hqH : pg4Incident q H = true) :
    ∀ x ∈ L.points, pg4Incident x H = true := by
  exact line_in_plane_of_pair L.1.1 L.1.2 H p q L.2 hpq hpL hqL hpH hqH

theorem encoded_unique_line (L M : EncodedLine) {p q : PG4Index}
    (hpq : p ≠ q) (hpL : p ∈ L.points) (hqL : q ∈ L.points)
    (hpM : p ∈ M.points) (hqM : q ∈ M.points) : L.points = M.points := by
  have hpM' : pg4Incident p M.1.1 = true ∧ pg4Incident p M.1.2 = true := by
    simpa [EncodedLine.points, pg4LinePoints] using hpM
  have hqM' : pg4Incident q M.1.1 = true ∧ pg4Incident q M.1.2 = true := by
    simpa [EncodedLine.points, pg4LinePoints] using hqM
  have hLM : L.points ⊆ M.points := by
    intro x hxL
    have hxr := encoded_line_in_plane_of_pair L M.1.1 p q hpq hpL hqL hpM'.1 hqM'.1 x hxL
    have hxs := encoded_line_in_plane_of_pair L M.1.2 p q hpq hpL hqL hpM'.2 hqM'.2 x hxL
    simpa [EncodedLine.points, pg4LinePoints, hxr, hxs]
  exact Finset.eq_of_subset_of_card_le hLM (by rw [L.card, M.card])

private def rawIndices : List PG4Index :=
  List.ofFn id

private def rawLinePairs : List (PG4Index × PG4Index) :=
  rawIndices.product rawIndices

private def rawLineIsExternal (H p : PG4Index)
    (rs : PG4Index × PG4Index) : Bool :=
  decide (rs.1 ≠ rs.2 ∧ p ∈ pg4LinePoints rs.1 rs.2 ∧
    ∃ x ∈ pg4LinePoints rs.1 rs.2, pg4Incident x H = false)

/-- A deterministic first external line.  Separating selection from
verification prevents `native_decide` from repeatedly exploring nested
existential witnesses. -/
private def firstExternalRaw (H p : PG4Index) : PG4Index × PG4Index :=
  (rawLinePairs.find? (rawLineIsExternal H p)).getD (0, 1)

/-- A deterministic second external line, chosen only after the first one is
fixed.  The search is linear in the list of encoded lines. -/
private def secondExternalRaw (H p : PG4Index) : PG4Index × PG4Index :=
  let rs := firstExternalRaw H p
  (rawLinePairs.find? fun tu ↦
    rawLineIsExternal H p tu &&
      decide (pg4LinePoints rs.1 rs.2 ∩ pg4LinePoints tu.1 tu.2 = {p})).getD (0, 1)

/-- Fixed-choice verification for the two external lines.  Unlike the old
certificate, this proposition contains no existential search over line
pairs: both witnesses have already been computed by the definitions above. -/
private theorem externalRaw_spec : ∀ H p : PG4Index,
    pg4Incident p H = true →
    let rs := firstExternalRaw H p
    let tu := secondExternalRaw H p
    rs.1 ≠ rs.2 ∧ tu.1 ≠ tu.2 ∧
      p ∈ pg4LinePoints rs.1 rs.2 ∧
      p ∈ pg4LinePoints tu.1 tu.2 ∧
      (∃ x ∈ pg4LinePoints rs.1 rs.2, pg4Incident x H = false) ∧
      (∃ x ∈ pg4LinePoints tu.1 tu.2, pg4Incident x H = false) ∧
      pg4LinePoints rs.1 rs.2 ∩ pg4LinePoints tu.1 tu.2 = {p} := by
  native_decide

theorem encoded_two_external_lines (H p : PG4Index)
    (hpH : pg4Incident p H = true) :
    ∃ L M : EncodedLine,
      p ∈ L.points ∧ p ∈ M.points ∧
      (∃ x ∈ L.points, pg4Incident x H = false) ∧
      (∃ x ∈ M.points, pg4Incident x H = false) ∧
      L.points ∩ M.points = {p} := by
  let rs := firstExternalRaw H p
  let tu := secondExternalRaw H p
  have hs := externalRaw_spec H p hpH
  change rs.1 ≠ rs.2 ∧ tu.1 ≠ tu.2 ∧
      p ∈ pg4LinePoints rs.1 rs.2 ∧
      p ∈ pg4LinePoints tu.1 tu.2 ∧
      (∃ x ∈ pg4LinePoints rs.1 rs.2, pg4Incident x H = false) ∧
      (∃ x ∈ pg4LinePoints tu.1 tu.2, pg4Incident x H = false) ∧
      pg4LinePoints rs.1 rs.2 ∩ pg4LinePoints tu.1 tu.2 = {p} at hs
  rcases hs with ⟨hrs, htu, hpL, hpM, hLext, hMext, hLM⟩
  exact ⟨⟨rs, hrs⟩, ⟨tu, htu⟩, hpL, hpM, hLext, hMext, hLM⟩

end GrassmannDegreeOne.Binary
