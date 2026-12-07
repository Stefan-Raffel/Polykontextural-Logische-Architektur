import Reformulation.Proemial.ChoiceVectors
import Reformulation.Proemial.TournamentSplitThree
import Reformulation.Kenogram.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Proemial.Randtafel — Vorzüge, Verteilungen, Randtafel, Zulassung, Filter, Spiegelung

STANDALONE, NICHT im Aggregat;  Target `Probes`.  AxiomGate unberührt.  Bau nach
`KorpusRev2/Spec_Instanz_Randtafel_Filter_Verteilung_Spiegelung_Phase3_nach_Faden_Rev12_Fassung9_07_12_Mathematiker.md`
(Mathematiker, 07.12.2026 17:58;  Architekt 17:57).  Grundlage:  Faden Rev12 Fassung 9
(`Faden_Rev12_System_Subjektivitaet_und_Proemialrelation_Fassung9_07_12_Mathematiker.md`, md5 cccf49ab, angenommen 17:56),
Phasenbild `Buridan_Phasenbild_Stand_07_12c.md` (md5 f3625f2b), Teil A:  K1–K12, L1–L9.  Vom Faden steht hier nichts als Satz.

**Formalisiert wird der Ort, an dem der Wille eintritt, nicht der Wille.**  Kein Satz dieser Datei tut einen Schritt
Relator → Relatum, keiner beschreibt einen Akt der Auswahl.  Die offene Kontextur einer Verteilung (`verteilung w`, an
`offen w` gleich `none`) ist der Ort;  was dort genommen wird, steht nicht in dieser Datei.

**Ertrag oder Benennung (§4).**  Überwiegend BENENNUNG mit Zählung:  endliche Kombinatorik über drei Paaren
(Vorzüge, Randtafeln, Kerne).  Die drei allgemeinen Sätze `deflationaer_normalform`, `bahn_ganz_oder_leer`/`bahn_nicht_eins`,
`kein_festes_element`/`keine_aequivariante_auswahl` (Spec S3–S5, Phasenbild L1–L3) sind allgemeine Tatsachen über
deflationäre Abbildungen und Gruppenwirkungen — FOLGERUNG im Sinn der Skala, aber ohne PKL-Begriff formulierbar;
Mathlib-Entsprechungen nicht gesucht (kein Mathlib-Stand gemessen).

**Erste Wache, vorab (Spec §0).**  Alles hier ist generisch:  Turniere auf drei Punkten, Abbildungen auf drei Paare,
Gruppenwirkungen auf endlichen Mengen.  Günther-eigen ist allein die Lesung (Verwerfung = Rejektionswert, Form der
Person);  sie steht in Docstrings mit Marke, nie im Namen eines Satzes als Behauptung.

**Marken.**
QUELLENFEST:  Rejektionswert, Transjunktion (Günther, Cybernetic Ontology S. 28), die drei Arten der Verwerfung (S. 30).
SETZUNG:  Randtafel (Mathematiker), offene Randtafel (Protopóros, Phasenbild L9);  Filter = Zulassung (ENTSCHEID des
Architekten 07.12., 17:08).
ZUORDNUNG:  Es/Ich/Du an die Paare (BdM 1963, standpunktabhängig);  `G 0` / `G 2` an Erkennen / Wollen;  ω an die
Projektion;  offen = Schwebe;  F1 („verwirft nur total") an die Form der Person (S. 30).
gerechnet:  die Zahlen in S1, S2, S6–S13.

**Konvention (Spec §1).**  Werte `Fin 3`;  Hausnummern 1, 2, 3 ↔ `0, 1, 2`.  Kontexturen sind `Pairs 3` aus
`ChoiceVectors` (wiederverwendet):  `es = (0,1)`, `ich = (1,2)`, `du = (0,2)`.  `third p` ist der Wert außerhalb von `p`.
ω = `Equiv.swap 0 2` (Haus:  (1 3)).  τ tauscht die zwei Plätze `(a,b)`, `(b,a)`.  Haus G_1 / G_2 / G_3 = hier `G 0 / G 1 / G 2`.

**Abweichungen von der Spec (im Befund begründet).**
* D2 heißt hier `IsVorzug` (Prädikat auf `Pairs 3 → Fin 3`) statt `Wahl`:  stehende Namensregel des Hauses, kein Lean-Name
  mit „Wahl".  Der Inhalt ist D2 wörtlich:  ein Vorzug je Kontextur.
* D7 (Filter) und S3 auf `Set`, durchgehalten;  S3 gilt dann ohne Endlichkeit.  Eine `Finset`-Fassung von S3 steht daneben.
* S2 „genau zwei σ" als Gleichwertigkeit `σ 0 = 2 ↔ σ = ω ∨ σ = ζ`, nicht als Kardinalzahl.
* ω (D9, Spec §1 `Equiv.swap 0 2`) ist von Hand gebaut;  `omega_eq_swap` hält die Gleichheit mit `Equiv.swap 0 2`.
* D9 ist für jede Permutation σ gebaut (`smulCtx`, `smulV`, `smulT`, `smulP`), S2 und S11 für jede σ bewiesen und an ω
  eingesetzt.

**Wiederverwendet:**  `ChoiceVectors.Pairs`;  `TournamentSplitThree.opTournament`, `TransitiveT` (Brücke `hierarchie_iff_transitiv`);
`Kenogram.relabel` (S13).  `ContextureOverlap.IsElemContexture` und `NegatorContexture` nicht gebraucht.

**Choice (gemessen, Wachen am Dateiende).**  `Classical.choice` tragen genau:  die zwölf Kardinalsätze `card_*` (über die
`Fintype`-Instanzen, Fallstrick 10);  `omega_eq_swap` (über `Equiv.swap`, Fallstrick 10 — darum sind ω und ζ von Hand
definiert, und alle Sätze über ω sind choice-frei);  `deflationaer_normalform`, `deflationaer_normalform_finset`,
`bahn_ganz_oder_leer`, `keine_aequivariante_auswahl` — die allgemeinen Sätze auf `Set`/`Finset`/Bahnen, wo der Satz vom
ausgeschlossenen Dritten über eine nicht entscheidbare Mitgliedschaft in der Sache liegt (Komplement, Nichtleere).  Alle
übrigen laufen über eigene Entscheidungsinstanzen für `∀ p : Ctx`, `∀ x : Platz`, `∀ f : Ctx → _` und sind choice-frei;
`filt_bahn_leer` wurde dafür mit `Decidable.byContradiction` statt `by_contra`/`not_not` geführt.
-/

namespace Reformulation.Proemial.Randtafel

open Reformulation.Proemial.ChoiceVectors (Pairs)
open Reformulation.Proemial.TournamentSplitThree (opTournament TransitiveT)

/-! ## Teil 1 — Kontexturen (D1) -/

/-- **D1.**  Die drei Kontexturen, als `Pairs 3` (ChoiceVectors). -/
abbrev Ctx := Pairs 3

/-- Die Kontextur `{0,1}` (Haus `{1,2}`).  Name Es:  ZUORDNUNG (BdM 1963). -/
def es : Ctx := ⟨(0, 1), by decide⟩
/-- Die Kontextur `{1,2}` (Haus `{2,3}`).  Name Ich:  ZUORDNUNG. -/
def ich : Ctx := ⟨(1, 2), by decide⟩
/-- Die Kontextur `{0,2}` (Haus `{1,3}`).  Name Du:  ZUORDNUNG. -/
def du : Ctx := ⟨(0, 2), by decide⟩

/-- Jede Kontextur ist eine der drei.  Choice-frei über die Komponenten. -/
theorem ctx_cases (p : Ctx) : p = es ∨ p = ich ∨ p = du := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  revert a b
  decide

theorem forall_ctx {P : Ctx → Prop} : (∀ p, P p) ↔ P es ∧ P ich ∧ P du :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ p => by
    rcases ctx_cases p with rfl | rfl | rfl <;> assumption⟩

theorem exists_ctx {P : Ctx → Prop} : (∃ p, P p) ↔ P es ∨ P ich ∨ P du :=
  ⟨fun ⟨p, hp⟩ => by rcases ctx_cases p with rfl | rfl | rfl <;> simp_all,
   fun h => by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

instance (priority := high) decForallCtx (P : Ctx → Prop) [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff _ forall_ctx.symm

instance (priority := high) decExistsCtx (P : Ctx → Prop) [DecidablePred P] : Decidable (∃ p, P p) :=
  decidable_of_iff _ exists_ctx.symm

/-- Eine Funktion auf den drei Kontexturen aus ihren drei Werten. -/
def mk3 {β : Type*} (a b c : β) (p : Ctx) : β :=
  if p = es then a else if p = ich then b else c

theorem eq_mk3 {β : Type*} (f : Ctx → β) : f = mk3 (f es) (f ich) (f du) := by
  funext p
  rcases ctx_cases p with rfl | rfl | rfl <;> rfl

theorem forall_fun {β : Type*} {P : (Ctx → β) → Prop} :
    (∀ f, P f) ↔ ∀ a b c : β, P (mk3 a b c) :=
  ⟨fun h _ _ _ => h _, fun h f => by rw [eq_mk3 f]; exact h _ _ _⟩

instance (priority := high) decForallFunFin (P : (Ctx → Fin 3) → Prop) [DecidablePred P] :
    Decidable (∀ f, P f) :=
  decidable_of_iff _ forall_fun.symm

/-- `∀ o : Option (Fin 3)` choice-frei. -/
instance (priority := high) decForallOptFin (P : Option (Fin 3) → Prop) [DecidablePred P] :
    Decidable (∀ o, P o) :=
  decidable_of_iff (P none ∧ ∀ v : Fin 3, P (some v))
    ⟨fun ⟨h0, h1⟩ o => by cases o with | none => exact h0 | some v => exact h1 v,
     fun h => ⟨h _, fun _ => h _⟩⟩

instance (priority := high) decForallFunOpt (P : (Ctx → Option (Fin 3)) → Prop) [DecidablePred P] :
    Decidable (∀ f, P f) :=
  decidable_of_iff _ forall_fun.symm

/-- `v` liegt in der Kontextur `p`. -/
def Mem (v : Fin 3) (p : Ctx) : Prop := v = p.1.1 ∨ v = p.1.2

instance (v : Fin 3) (p : Ctx) : Decidable (Mem v p) := inferInstanceAs (Decidable (_ ∨ _))

/-- **`c p`:**  der dritte Wert, das Element von `Fin 3 ∖ p`  (Es ↦ 2, Ich ↦ 0, Du ↦ 1). -/
def third (p : Ctx) : Fin 3 :=
  if p.1.1.val + p.1.2.val = 1 then 2 else if p.1.1.val + p.1.2.val = 3 then 0 else 1

/-- Die Kontextur ohne `w`:  `offen w` (Spec D3, `p_w`). -/
def offen (w : Fin 3) : Ctx := if w = 2 then es else if w = 0 then ich else du

/-- Der andere Wert von `p` (für `v ∈ p`). -/
def other (p : Ctx) (v : Fin 3) : Fin 3 := if v = p.1.1 then p.1.2 else p.1.1

theorem mem_iff_ne_third : ∀ (v : Fin 3) (p : Ctx), Mem v p ↔ v ≠ third p := by decide

theorem third_offen : ∀ w : Fin 3, third (offen w) = w := by decide

theorem offen_third : ∀ p : Ctx, offen (third p) = p := by decide

theorem third_es : third es = 2 := rfl
theorem third_ich : third ich = 0 := rfl
theorem third_du : third du = 1 := rfl

/-! ## Teil 2 — Vorzüge, oben, Verteilungen (D2, D3;  S1) -/

/-- **D2.**  Ein Vorzug je Kontextur:  `κ p ∈ p`.  (Spec:  „Wahl";  hier `IsVorzug`, siehe Kopf.) -/
def IsVorzug (κ : Ctx → Fin 3) : Prop := ∀ p, Mem (κ p) p

/-- **D3.**  `w` steht oben:  jede Kontextur, die `w` enthält, zieht `w` vor. -/
def IsTop (κ : Ctx → Fin 3) (w : Fin 3) : Prop := ∀ p, Mem w p → κ p = w

/-- Hierarchie:  es gibt einen obersten Wert. -/
def Hierarchie (κ : Ctx → Fin 3) : Prop := ∃ w, IsTop κ w

/-- Kreis:  keine Hierarchie. -/
def Kreis (κ : Ctx → Fin 3) : Prop := ¬ Hierarchie κ

/-- **`G w`:**  die Vorzüge mit `w` oben (die Verteilung `w`). -/
def InG (w : Fin 3) (κ : Ctx → Fin 3) : Prop := IsVorzug κ ∧ IsTop κ w

instance (κ : Ctx → Fin 3) : Decidable (IsVorzug κ) := inferInstanceAs (Decidable (∀ _, _))
instance (κ : Ctx → Fin 3) (w : Fin 3) : Decidable (IsTop κ w) := inferInstanceAs (Decidable (∀ _, _))
instance (κ : Ctx → Fin 3) : Decidable (Hierarchie κ) := inferInstanceAs (Decidable (∃ _, _))
instance (κ : Ctx → Fin 3) : Decidable (Kreis κ) := inferInstanceAs (Decidable (¬ _))
instance (w : Fin 3) (κ : Ctx → Fin 3) : Decidable (InG w κ) := inferInstanceAs (Decidable (_ ∧ _))

/-- **S1.**  Es gibt acht Vorzüge.  [Phasenbild K1]  gerechnet. -/
theorem card_vorzug : Fintype.card {κ : Ctx → Fin 3 // IsVorzug κ} = 8 := by decide

/-- **S1.**  Sechs Hierarchien.  [K1]  gerechnet. -/
theorem card_hierarchie : Fintype.card {κ : Ctx → Fin 3 // IsVorzug κ ∧ Hierarchie κ} = 6 := by decide

/-- **S1.**  Zwei Kreise.  [K1]  gerechnet. -/
theorem card_kreis : Fintype.card {κ : Ctx → Fin 3 // IsVorzug κ ∧ Kreis κ} = 2 := by decide

/-- **S1.**  Jede Verteilung `G w` hat zwei Elemente.  [K1]  gerechnet. -/
theorem card_G : ∀ w : Fin 3, Fintype.card {κ : Ctx → Fin 3 // InG w κ} = 2 := by decide

/-- **S1.**  Zwei Elemente von `G w` unterscheiden sich genau an `offen w`;  an den zwei Kontexturen mit `w` sind
sie einig.  [K1]  Choice-frei. -/
theorem G_unterschied : ∀ (w : Fin 3) (κ κ' : Ctx → Fin 3), InG w κ → InG w κ' → (∃ p, κ p ≠ κ' p) →
    ∀ p, (κ p ≠ κ' p ↔ p = offen w) := by decide

/-- Der oberste Wert eines Vorzugs ist eindeutig. -/
theorem top_eindeutig : ∀ (κ : Ctx → Fin 3) (w w' : Fin 3), IsVorzug κ → IsTop κ w → IsTop κ w' → w = w' := by
  decide

/-- **S1, Brücke zu `TournamentSplitThree`.**  Ein Vorzug ist genau dann eine Hierarchie, wenn das Turnier seiner
drei Bits (`true` = der höhere Wert wird vorgezogen, wie in `localOp`) transitiv ist.  Choice-frei. -/
theorem hierarchie_iff_transitiv : ∀ κ : Ctx → Fin 3, IsVorzug κ →
    (Hierarchie κ ↔ TransitiveT (opTournament (decide (κ es = 1)) (decide (κ ich = 2)) (decide (κ du = 2)))) := by
  decide

/-! ## Teil 3 — Spiegelung (D9;  S2) -/

/-- Die Abbildung von ω, von Hand (`Equiv.swap` trägt `Classical.choice`, Fallstrick 10). -/
def ωf (x : Fin 3) : Fin 3 := if x = 0 then 2 else if x = 2 then 0 else x

/-- **ω** (Haus:  (1 3)), von Hand;  `omega_eq_swap` ist die Brücke zu `Equiv.swap 0 2`. -/
def ω : Equiv.Perm (Fin 3) where
  toFun := ωf
  invFun := ωf
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

/-- Die Abbildung von ζ:  der Zyklus `0 ↦ 2 ↦ 1 ↦ 0`. -/
def ζf (x : Fin 3) : Fin 3 := if x = 0 then 2 else if x = 2 then 1 else 0

/-- Die Umkehrung von ζ. -/
def ζg (x : Fin 3) : Fin 3 := if x = 2 then 0 else if x = 1 then 2 else 1

/-- **ζ**, die zweite Permutation mit `0 ↦ 2`. -/
def ζ : Equiv.Perm (Fin 3) where
  toFun := ζf
  invFun := ζg
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

/-- **Brücke (Spec §1):**  ω ist `Equiv.swap 0 2`. -/
theorem omega_eq_swap : ω = Equiv.swap 0 2 := by
  refine Equiv.ext fun x => ?_
  revert x; decide

/-- Wirkung einer Permutation auf die Kontexturen (über den dritten Wert). -/
def smulCtx (σ : Equiv.Perm (Fin 3)) (p : Ctx) : Ctx := offen (σ (third p))

theorem third_smulCtx (σ : Equiv.Perm (Fin 3)) (p : Ctx) : third (smulCtx σ p) = σ (third p) :=
  third_offen _

theorem mem_smulCtx (σ : Equiv.Perm (Fin 3)) (v : Fin 3) (p : Ctx) :
    Mem v (smulCtx σ p) ↔ Mem (σ.symm v) p := by
  rw [mem_iff_ne_third, mem_iff_ne_third, third_smulCtx]
  constructor
  · intro h h'; apply h; rw [← h', Equiv.apply_symm_apply]
  · intro h h'; apply h; rw [h', Equiv.symm_apply_apply]

theorem smulCtx_symm (σ : Equiv.Perm (Fin 3)) (p : Ctx) : smulCtx σ (smulCtx σ.symm p) = p := by
  unfold smulCtx
  rw [third_offen, Equiv.apply_symm_apply, offen_third]

/-- **D9 auf Vorzügen:**  `(σ • κ) q = σ (κ (σ⁻¹ • q))`. -/
def smulV (σ : Equiv.Perm (Fin 3)) (κ : Ctx → Fin 3) (q : Ctx) : Fin 3 := σ (κ (smulCtx σ.symm q))

theorem isVorzug_smulV (σ : Equiv.Perm (Fin 3)) (κ : Ctx → Fin 3) : IsVorzug (smulV σ κ) ↔ IsVorzug κ := by
  constructor
  · intro h p
    have := h (smulCtx σ p)
    rw [mem_smulCtx] at this
    unfold smulV at this
    rwa [Equiv.symm_apply_apply, show smulCtx σ.symm (smulCtx σ p) = p by
      simpa using smulCtx_symm σ.symm p] at this
  · intro h q
    have hm := (mem_smulCtx σ (σ (κ (smulCtx σ.symm q))) (smulCtx σ.symm q)).mpr
      (by rw [Equiv.symm_apply_apply]; exact h _)
    rw [smulCtx_symm] at hm
    exact hm

theorem isTop_smulV (σ : Equiv.Perm (Fin 3)) (κ : Ctx → Fin 3) (w : Fin 3) :
    IsTop (smulV σ κ) (σ w) ↔ IsTop κ w := by
  have hs : ∀ p, smulCtx σ.symm (smulCtx σ p) = p := fun p => by simpa using smulCtx_symm σ.symm p
  constructor
  · intro h p hp
    have hm : Mem (σ w) (smulCtx σ p) := by rw [mem_smulCtx, Equiv.symm_apply_apply]; exact hp
    have := h _ hm
    unfold smulV at this
    rw [hs] at this
    exact σ.injective this
  · intro h q hq
    rw [← smulCtx_symm σ q, mem_smulCtx, Equiv.symm_apply_apply] at hq
    show σ (κ (smulCtx σ.symm q)) = σ w
    rw [h _ hq]

theorem inG_smulV (σ : Equiv.Perm (Fin 3)) (κ : Ctx → Fin 3) (w : Fin 3) :
    InG (σ w) (smulV σ κ) ↔ InG w κ := by
  unfold InG; rw [isVorzug_smulV, isTop_smulV]

/-- **S2.**  `ω • G 0 = G 2`, in beiden Richtungen.  [K4]  Choice-frei. -/
theorem omega_G0_G2 (κ : Ctx → Fin 3) : InG 2 (smulV ω κ) ↔ InG 0 κ :=
  inG_smulV ω κ 0

/-- **S2.**  ω fixiert das Du und vertauscht Es und Ich.  [K4]  gerechnet. -/
theorem omega_ctx : smulCtx ω du = du ∧ smulCtx ω es = ich ∧ smulCtx ω ich = es := by decide

/-- Hilfssatz:  ein Element von `G 0`. -/
def κ0 : Ctx → Fin 3 := mk3 0 1 0

theorem κ0_G0 : InG 0 κ0 := by decide

/-- **S2.**  Eine Permutation trägt `G 0` in `G 2` genau dann, wenn sie `0` auf `2` schickt.  [K4, E4] -/
theorem traegt_G0_G2_iff (σ : Equiv.Perm (Fin 3)) :
    (∀ κ, InG 0 κ → InG 2 (smulV σ κ)) ↔ σ 0 = 2 := by
  constructor
  · intro h
    have h1 := (inG_smulV σ κ0 0).mpr κ0_G0
    have h2 := h κ0 κ0_G0
    exact top_eindeutig _ _ _ h1.1 h1.2 h2.2
  · intro h κ hκ
    have := (inG_smulV σ κ 0).mpr hκ
    rwa [h] at this

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

/-- **S2.**  Genau zwei Permutationen schicken `0` auf `2`:  ω und ζ.  [K4, E4] -/
theorem zwei_permutationen (σ : Equiv.Perm (Fin 3)) : σ 0 = 2 ↔ σ = ω ∨ σ = ζ := by
  constructor
  · intro h0
    have h1 : σ 1 ≠ 2 := fun e => absurd (σ.injective (e.trans h0.symm)) (by decide)
    have h2a : σ 2 ≠ 2 := fun e => absurd (σ.injective (e.trans h0.symm)) (by decide)
    have h12 : σ 1 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
    have key : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → a ≠ b →
        (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
    rcases key _ _ h1 h2a h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; refine Equiv.ext fun x => ?_
      rcases fin3_cases x with rfl | rfl | rfl
      · rw [h0]; decide
      · rw [e1]; decide
      · rw [e2]; decide
    · right; refine Equiv.ext fun x => ?_
      rcases fin3_cases x with rfl | rfl | rfl
      · rw [h0]; decide
      · rw [e1]; decide
      · rw [e2]; decide
  · rintro (rfl | rfl) <;> decide

/-- **S2.**  Unter den Permutationen mit `0 ↦ 2` ist ω die einzige, die das Du fixiert.  [K4, E4] -/
theorem omega_einzig_du (σ : Equiv.Perm (Fin 3)) : σ 0 = 2 ∧ smulCtx σ du = du ↔ σ = ω := by
  constructor
  · rintro ⟨h0, hd⟩
    rcases (zwei_permutationen σ).mp h0 with h | h
    · exact h
    · subst h; exact absurd hd (by decide)
  · rintro rfl; decide

/-! ## Teil 4 — allgemeine Sätze über Filter auf Bahnen (S3–S5;  L1–L3) -/

/-- **S3 (L1), Normalform, auf `Set`.**  Ist `F` deflationär und verträgt es binäre Vereinigungen, so ist
`F Y = Y ∩ F univ`.  Ohne Endlichkeit.  [L1]  SETZUNG:  Filter = Zulassung (ENTSCHEID 07.12., 17:08). -/
theorem deflationaer_normalform {α : Type*} (F : Set α → Set α) (hdef : ∀ Y, F Y ⊆ Y)
    (hun : ∀ Y Z, F (Y ∪ Z) = F Y ∪ F Z) (Y : Set α) : F Y = Y ∩ F Set.univ := by
  have hu : F Set.univ = F Y ∪ F Yᶜ := by rw [← hun, Set.union_compl_self]
  ext x
  constructor
  · intro hx
    exact ⟨hdef Y hx, by rw [hu]; exact Or.inl hx⟩
  · rintro ⟨hY, hF⟩
    rw [hu] at hF
    rcases hF with h | h
    · exact h
    · exact absurd hY (hdef _ h)

/-- **S3 (L1), dieselbe Normalform auf `Finset` über einem endlichen Typ** (Wortlaut der Spec). -/
theorem deflationaer_normalform_finset {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α → Finset α)
    (hdef : ∀ Y, F Y ⊆ Y) (hun : ∀ Y Z, F (Y ∪ Z) = F Y ∪ F Z) (Y : Finset α) :
    F Y = Y ∩ F Finset.univ := by
  have hu : F Finset.univ = F Y ∪ F Yᶜ := by rw [← hun, Finset.union_compl]
  ext x
  constructor
  · intro hx
    exact Finset.mem_inter.mpr ⟨hdef Y hx, by rw [hu]; exact Finset.mem_union_left _ hx⟩
  · intro hx
    obtain ⟨hY, hF⟩ := Finset.mem_inter.mp hx
    rw [hu] at hF
    rcases Finset.mem_union.mp hF with h | h
    · exact h
    · exact absurd hY (Finset.mem_compl.mp (hdef _ h))

section Bahnen
variable {Γ α : Type*} [Group Γ] [MulAction Γ α]

/-- **S4 (L2).**  Ist `A` Γ-stabil, so liegt jede Bahn ganz in `A` oder trifft `A` nicht.  [L2] -/
theorem bahn_ganz_oder_leer (A : Set α) (hA : ∀ g : Γ, ∀ a ∈ A, g • a ∈ A) (x : α) :
    MulAction.orbit Γ x ∩ A = ∅ ∨ MulAction.orbit Γ x ⊆ A := by
  by_cases h : (MulAction.orbit Γ x ∩ A).Nonempty
  · right
    obtain ⟨y, ⟨g, rfl⟩, hy⟩ := h
    rintro z ⟨h', rfl⟩
    have := hA (h' * g⁻¹) _ hy
    rwa [smul_smul, mul_assoc, inv_mul_cancel, mul_one] at this
  · left
    exact Set.not_nonempty_iff_eq_empty.mp h

/-- **S4 (L2), zweiter Teil.**  Enthält Γ ein fixpunktfreies Element, so trifft keine Bahn ein Γ-stabiles `A` in
genau einem Punkt.  [L2] -/
theorem bahn_nicht_eins (A : Set α) (hA : ∀ g : Γ, ∀ a ∈ A, g • a ∈ A)
    (hfrei : ∃ g : Γ, ∀ a : α, g • a ≠ a) (x : α) :
    ¬ ∃ y, MulAction.orbit Γ x ∩ A = {y} := by
  rintro ⟨y, hy⟩
  obtain ⟨g, hg⟩ := hfrei
  have hyB : y ∈ MulAction.orbit Γ x ∩ A := by rw [hy]; rfl
  have hgy : g • y ∈ MulAction.orbit Γ x ∩ A := by
    refine ⟨?_, hA g y hyB.2⟩
    obtain ⟨h, hh⟩ := hyB.1
    exact ⟨g * h, by show (g * h) • x = g • y; rw [mul_smul]; exact congrArg (g • ·) hh⟩
  rw [hy] at hgy
  exact hg y hgy

/-- **S5 (L3).**  Hat eine Bahn mehr als ein Element, so hat sie kein Γ-festes Element.  [L3, Φ3.5] -/
theorem kein_festes_element (x : α) (hmehr : ∃ y ∈ MulAction.orbit Γ x, y ≠ x) :
    ¬ ∃ b ∈ MulAction.orbit Γ x, ∀ g : Γ, g • b = b := by
  rintro ⟨b, ⟨g, rfl⟩, hb⟩
  obtain ⟨y, ⟨h, rfl⟩, hy⟩ := hmehr
  apply hy
  show h • x = x
  have hb' : ∀ k : Γ, k • (g • x) = g • x := hb
  have hgx : g • x = x := by
    have := hb' g⁻¹
    rw [smul_smul, inv_mul_cancel, one_smul] at this
    exact this.symm
  calc h • x = (h * g⁻¹) • (g • x) := by rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one]
    _ = g • x := hb' _
    _ = x := hgx

open Pointwise in
/-- **S5 (L3), Folge.**  Es gibt keine Γ-äquivariante Auswahl aus einer Bahn mit mehr als einem Element.  [L3] -/
theorem keine_aequivariante_auswahl (x : α) (hmehr : ∃ y ∈ MulAction.orbit Γ x, y ≠ x) :
    ¬ ∃ c : Set α → α, c (MulAction.orbit Γ x) ∈ MulAction.orbit Γ x ∧
      ∀ g : Γ, c (g • MulAction.orbit Γ x) = g • c (MulAction.orbit Γ x) := by
  rintro ⟨c, hc, heq⟩
  apply kein_festes_element x hmehr
  refine ⟨_, hc, fun g => ?_⟩
  rw [← heq g, MulAction.smul_orbit]

end Bahnen

/-! ## Teil 5 — Plätze, Kerne, Annahmemenge (D5, D10;  S6, S7) -/

-- Die Kardinalsätze über 729 Kerne brauchen eine tiefere Rekursion im `decide`.
set_option maxRecDepth 100000

/-- **D5.**  Die sechs Plätze `(a, b)` mit `a ≠ b`. -/
abbrev Platz := {x : Fin 3 × Fin 3 // x.1 ≠ x.2}

theorem forall_platz {P : Platz → Prop} : (∀ x, P x) ↔ ∀ a b : Fin 3, ∀ h : a ≠ b, P ⟨(a, b), h⟩ :=
  ⟨fun h _ _ _ => h _, fun h ⟨⟨a, b⟩, hab⟩ => h a b hab⟩

instance (priority := high) decForallPlatz (P : Platz → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff _ forall_platz.symm

/-- Die Kontextur eines Platzes. -/
def ctxOf (x : Platz) : Ctx := offen (third' x.1.1 x.1.2)
where
  /-- der dritte Wert zu zwei Werten -/
  third' (a b : Fin 3) : Fin 3 := if a.val + b.val = 1 then 2 else if a.val + b.val = 3 then 0 else 1

/-- **τ.**  Stellentausch `(a, b) ↦ (b, a)`. -/
def tau (x : Platz) : Platz := ⟨(x.1.2, x.1.1), x.2.symm⟩

theorem tau_tau (x : Platz) : tau (tau x) = x := rfl

theorem ctxOf_tau : ∀ x : Platz, ctxOf (tau x) = ctxOf x := by decide

/-- Ein Platz liegt in seiner Kontextur:  beide Werte. -/
theorem mem_ctxOf : ∀ x : Platz, Mem x.1.1 (ctxOf x) ∧ Mem x.1.2 (ctxOf x) := by decide

/-- Der Platz `(a, b)` einer Kontextur `{a < b}` liegt in ihr. -/
theorem ctxOf_pair : ∀ p : Ctx, ctxOf ⟨(p.1.1, p.1.2), ne_of_lt p.2⟩ = p := by decide

/-- **D10.**  Ein Kern:  sechs Plätze, je ein Wert. -/
abbrev Kern := Platz → Fin 3

/-- **D10.**  Annahme am Platz `x`:  der Wert liegt in der Kontextur des Platzes. -/
def Acc (f : Kern) (x : Platz) : Prop := Mem (f x) (ctxOf x)

instance (f : Kern) (x : Platz) : Decidable (Acc f x) := inferInstanceAs (Decidable (Mem _ _))

/-- Die Annahmemenge ist τ-stabil. -/
def TauStabil (f : Kern) : Prop := ∀ x, Acc f x → Acc f (tau x)

/-- **D10.**  Partielle Verwerfung an `p`:  genau einer der zwei Plätze von `p` ist angenommen. -/
def PartiellAn (f : Kern) (p : Ctx) : Prop := ∃ x : Platz, ctxOf x = p ∧ Acc f x ∧ ¬ Acc f (tau x)

/-- **S6 (L8), F1 = total.**  Die Annahmemenge eines Kerns ist genau dann τ-stabil, wenn der Kern an keiner
Kontextur partiell verwirft.  Allgemein, ohne Rechnung.  [L8]  ZUORDNUNG:  F1 = „Form der Person" (Cybernetic
Ontology S. 30:  partielle Verwerfung = „a thought", totale undifferenzierte = „an 'objective' subject or person",
QUELLENFEST). -/
theorem tauStabil_iff (f : Kern) : TauStabil f ↔ ∀ p, ¬ PartiellAn f p := by
  constructor
  · rintro h p ⟨x, -, hx, hnx⟩
    exact hnx (h x hx)
  · intro h x hx
    by_contra hn
    exact h _ ⟨x, rfl, hx, hn⟩

instance (f : Kern) : Decidable (TauStabil f) := inferInstanceAs (Decidable (∀ _, _))

/-- **S6.**  729 Kerne.  [L8]  gerechnet. -/
theorem card_kern : Fintype.card Kern = 729 := by decide

/-- **S6.**  125 Kerne mit τ-stabiler Annahmemenge.  [L8]  gerechnet. -/
theorem card_tauStabil : Fintype.card {f : Kern // TauStabil f} = 125 := by decide

/-- **S6.**  604 Kerne verwerfen an einer Kontextur partiell.  [L8]  gerechnet. -/
theorem card_partiell : Fintype.card {f : Kern // ¬ TauStabil f} = 604 := by decide

/-- **D10/L4.**  Die Ordnung als Annahmemenge:  `(a, b)` mit `a < b`. -/
def Aless (x : Platz) : Prop := x.1.1 < x.1.2

instance (x : Platz) : Decidable (Aless x) := inferInstanceAs (Decidable (_ < _))

/-- **S7 (L4).**  `A_<` trifft jede τ-Bahn in genau einem Platz.  [L4]  Choice-frei. -/
theorem aless_eine_von_zwei : ∀ x : Platz, Aless x ↔ ¬ Aless (tau x) := by decide

/-- **S7 (L4).**  Jeder Kern mit Annahmemenge `A_<` verwirft an jeder Kontextur partiell.  [L4] -/
theorem aless_partiell (f : Kern) (hf : ∀ x, Acc f x ↔ Aless x) : ∀ p, PartiellAn f p := by
  intro p
  let x : Platz := ⟨(p.1.1, p.1.2), ne_of_lt p.2⟩
  have hx : Aless x := p.2
  exact ⟨x, ctxOf_pair p, (hf x).mpr hx, fun h => ((aless_eine_von_zwei x).mp hx) ((hf _).mp h)⟩

instance (f : Kern) : Decidable (∀ x, Acc f x ↔ Aless x) := inferInstance

/-- **S7 (L4).**  Es sind acht.  [L4]  gerechnet. -/
theorem card_aless : Fintype.card {f : Kern // ∀ x, Acc f x ↔ Aless x} = 8 := by decide

/-! ## Teil 6 — Randtafeln, Zulassung, Filter (D4, D6–D8;  S8–S10) -/

/-- **D4.**  Eine Randtafel:  je Kontextur ein Wert oder offen (`none`).  SETZUNG (Mathematiker;  offen:  Protopóros). -/
abbrev Tafel := Ctx → Option (Fin 3)

/-- Annahme an `p`. -/
def Annahme (θ : Tafel) (p : Ctx) : Prop := ∃ v, θ p = some v ∧ Mem v p

/-- Verwerfung an `p`:  der dritte Wert.  QUELLENFEST (Cybernetic Ontology S. 28):  „Any value that does not accept
the proffered choice is a rejection value". -/
def Verwerfung (θ : Tafel) (p : Ctx) : Prop := θ p = some (third p)

/-- Total:  keine Kontextur offen. -/
def Total (θ : Tafel) : Prop := ∀ p, θ p ≠ none

instance (θ : Tafel) (p : Ctx) : Decidable (Annahme θ p) :=
  match h : θ p with
  | some v => decidable_of_iff (Mem v p)
      ⟨fun hm => ⟨v, h, hm⟩, fun ⟨w, hw, hm⟩ => by rw [h] at hw; cases hw; exact hm⟩
  | none => isFalse (fun ⟨w, hw, _⟩ => by rw [h] at hw; cases hw)
instance (θ : Tafel) (p : Ctx) : Decidable (Verwerfung θ p) := inferInstanceAs (Decidable (_ = _))
instance (θ : Tafel) : Decidable (Total θ) := inferInstanceAs (Decidable (∀ _, _))

/-- **D6.**  Zulassung:  ein Platz ist zugelassen, wenn seine Kontextur nicht verworfen ist (offen oder
angenommen). -/
def Zul (θ : Tafel) : Set Platz := {x | θ (ctxOf x) ≠ some (third (ctxOf x))}

/-- **D7.**  Der Filter `F_A Y := Y ∩ A`, auf `Set`. -/
def Filt (A Y : Set Platz) : Set Platz := Y ∩ A

/-- **D8.**  Die Verteilung `w` als offene Randtafel:  `w` an den zwei Kontexturen mit `w`, offen an `offen w`. -/
def verteilung (w : Fin 3) : Tafel := fun p => if Mem w p then some w else none

/-- Die Bahn einer Kontextur:  ihre zwei Plätze. -/
def Bahn (p : Ctx) : Set Platz := {x | ctxOf x = p}

/-- **S8.**  64 Randtafeln.  [K12]  gerechnet. -/
theorem card_tafel : Fintype.card Tafel = 64 := by decide

/-- **S8.**  27 totale.  [K12]  gerechnet. -/
theorem card_total : Fintype.card {θ : Tafel // Total θ} = 27 := by decide

/-- Die Zahl der angenommenen Kontexturen eines Musters. -/
def anzahl (S : Ctx → Bool) : ℕ := [es, ich, du].countP fun p => S p

/-- **S8.**  Über einer Zulassung mit `k` angenommenen Kontexturen liegen `2 ^ k` totale Randtafeln.  [K12]
gerechnet (alle acht Muster). -/
theorem card_ueber_zulassung : ∀ S : Ctx → Bool,
    Fintype.card {θ : Tafel // Total θ ∧ ∀ p, (Annahme θ p ↔ S p = true)} = 2 ^ anzahl S := by
  rw [forall_fun]; decide

/-- **S8.**  Die totalen Randtafeln ohne Verwerfung entsprechen bijektiv den Vorzügen.  [K12] -/
def ohneVerwerfungEquiv : {θ : Tafel // ∀ p, Annahme θ p} ≃ {κ : Ctx → Fin 3 // IsVorzug κ} where
  toFun θ := ⟨fun p => (θ.1 p).getD 0, fun p => by
    obtain ⟨v, hv, hm⟩ := θ.2 p
    simp only [hv, Option.getD_some]; exact hm⟩
  invFun κ := ⟨fun p => some (κ.1 p), fun p => ⟨_, rfl, κ.2 p⟩⟩
  left_inv θ := by
    apply Subtype.ext; funext p
    obtain ⟨v, hv, -⟩ := θ.2 p
    simp [hv]
  right_inv κ := rfl

/-- **S9 (L7), leeres Feld.**  Der Filter der Zulassung leert die Bahn von `p` genau dann, wenn `p` verworfen ist.
[L7] -/
theorem filt_bahn_leer (θ : Tafel) (p : Ctx) :
    Filt (Zul θ) (Bahn p) = ∅ ↔ θ p = some (third p) := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => ?_
    have hx : (⟨(p.1.1, p.1.2), ne_of_lt p.2⟩ : Platz) ∈ Filt (Zul θ) (Bahn p) := by
      have hc : ctxOf ⟨(p.1.1, p.1.2), ne_of_lt p.2⟩ = p := ctxOf_pair p
      refine ⟨hc, ?_⟩
      show θ _ ≠ _
      rw [hc]; exact hn
    rw [h] at hx; exact hx
  · intro h
    ext x
    constructor
    · rintro ⟨hb, hz⟩
      have hb' : ctxOf x = p := hb
      exact absurd (by rw [hb']; exact h) hz
    · intro hx; exact hx.elim

/-- Ergänzung:  `θ'` ist total und stimmt mit `θ` überall dort überein, wo `θ` einen Wert hat. -/
def Ergaenzung (θ : Tafel) (θ' : Ctx → Fin 3) : Prop := ∀ p, θ p ≠ none → θ p = some (θ' p)

instance (θ : Tafel) (θ' : Ctx → Fin 3) : Decidable (Ergaenzung θ θ') :=
  inferInstanceAs (Decidable (∀ _, _))

/-- **S10 (L9).**  Die Verteilung `w` hat genau drei totale Ergänzungen.  [L9]  gerechnet. -/
theorem card_ergaenzung : ∀ w : Fin 3, Fintype.card {θ' : Ctx → Fin 3 // Ergaenzung (verteilung w) θ'} = 3 := by
  decide

/-- **S10 (L9).**  Eine Ergänzung der Verteilung `w` liegt genau dann in `G w`, wenn ihr Wert an `offen w` in
`offen w` liegt;  sonst ist dieser Wert `w` und verwirft `offen w`.  Choice-frei.  [L9, Fassung 9] -/
theorem ergaenzung_drei : ∀ (w : Fin 3) (θ' : Ctx → Fin 3), Ergaenzung (verteilung w) θ' →
    ((Mem (θ' (offen w)) (offen w) ↔ InG w θ') ∧
     (¬ Mem (θ' (offen w)) (offen w) ↔ θ' (offen w) = w)) := by
  decide

/-- **S10.**  Der Verwerfungswert der offenen Kontextur ist `w`. -/
theorem verwerfungswert_offen (w : Fin 3) : third (offen w) = w := third_offen w

/-! ## Teil 7 — Spiegelung auf Randtafeln und Plätzen (D9;  S11) -/

/-- **D9 auf Randtafeln:**  `(σ • θ) (σ • p) = Option.map σ (θ p)`. -/
def smulT (σ : Equiv.Perm (Fin 3)) (θ : Tafel) (q : Ctx) : Option (Fin 3) :=
  Option.map σ (θ (smulCtx σ.symm q))

/-- **D9 auf Plätzen:**  komponentenweise. -/
def smulP (σ : Equiv.Perm (Fin 3)) (x : Platz) : Platz :=
  ⟨(σ x.1.1, σ x.1.2), fun h => x.2 (σ.injective h)⟩

theorem smulP_symm (σ : Equiv.Perm (Fin 3)) (x : Platz) : smulP σ (smulP σ.symm x) = x := by
  apply Subtype.ext; simp [smulP]

theorem smulP_symm' (σ : Equiv.Perm (Fin 3)) (x : Platz) : smulP σ.symm (smulP σ x) = x := by
  apply Subtype.ext; simp [smulP]

/-- Die Kontextur eines Platzes ist die einzige, die beide Werte enthält. -/
theorem ctxOf_eq_iff : ∀ (x : Platz) (p : Ctx), ctxOf x = p ↔ (Mem x.1.1 p ∧ Mem x.1.2 p) := by
  decide

theorem ctxOf_smulP (σ : Equiv.Perm (Fin 3)) (x : Platz) : ctxOf (smulP σ x) = smulCtx σ (ctxOf x) := by
  rw [ctxOf_eq_iff, mem_smulCtx, mem_smulCtx]
  simp only [smulP, Equiv.symm_apply_apply]
  exact mem_ctxOf x

theorem smulCtx_symm' (σ : Equiv.Perm (Fin 3)) (p : Ctx) : smulCtx σ.symm (smulCtx σ p) = p := by
  simpa using smulCtx_symm σ.symm p

/-- **S11 (L5), punktweise.**  Für jede Permutation und jede Randtafel:  `σ • x` ist unter `σ • θ` genau dann
zugelassen, wenn `x` unter `θ` zugelassen ist.  Choice-frei bis auf die Profile von `Equiv`. -/
theorem zul_smul (σ : Equiv.Perm (Fin 3)) (θ : Tafel) (x : Platz) :
    smulP σ x ∈ Zul (smulT σ θ) ↔ x ∈ Zul θ := by
  simp only [Zul, Set.mem_setOf_eq, smulT, ctxOf_smulP, smulCtx_symm', third_smulCtx]
  constructor
  · intro h h'; apply h; rw [h']; rfl
  · intro h h'
    apply h
    cases hθ : θ (ctxOf x) with
    | none => rw [hθ] at h'; cases h'
    | some v =>
      rw [hθ] at h'
      simp only [Option.map_some, Option.some.injEq] at h'
      rw [σ.injective h']

/-- **S11 (L5).**  `A (ω • θ) = ω • A θ`, als Mengen, für jede Permutation.  [L5] -/
theorem zul_smul_bild (σ : Equiv.Perm (Fin 3)) (θ : Tafel) :
    Zul (smulT σ θ) = smulP σ '' Zul θ := by
  ext y
  constructor
  · intro hy
    refine ⟨smulP σ.symm y, ?_, smulP_symm σ y⟩
    rw [← zul_smul σ, smulP_symm]; exact hy
  · rintro ⟨x, hx, rfl⟩
    exact (zul_smul σ θ x).mpr hx

/-- **S11 (L5).**  Daraus:  `F_{A(σ•θ)} = σ ∘ F_{Aθ} ∘ σ⁻¹`.  [L5, F3] -/
theorem filt_smul (σ : Equiv.Perm (Fin 3)) (θ : Tafel) (Y : Set Platz) :
    Filt (Zul (smulT σ θ)) Y = smulP σ '' Filt (Zul θ) (smulP σ.symm '' Y) := by
  ext y
  simp only [Filt, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hY, hZ⟩
    refine ⟨smulP σ.symm y, ⟨⟨y, hY, rfl⟩, ?_⟩, smulP_symm σ y⟩
    rw [← zul_smul σ, smulP_symm]; exact hZ
  · rintro ⟨x, ⟨⟨z, hz, rfl⟩, hx⟩, rfl⟩
    refine ⟨by rw [smulP_symm]; exact hz, ?_⟩
    exact (zul_smul σ θ _).mpr hx

/-- **S11.**  `ω • θ_0 = θ_2` (Erkennen ↦ Wollen, ZUORDNUNG) und `ω • θ_1 = θ_1`.  [L5]  gerechnet. -/
theorem omega_verteilung : smulT ω (verteilung 0) = verteilung 2 ∧ smulT ω (verteilung 1) = verteilung 1 := by
  constructor <;> funext p <;> revert p <;> decide

/-! ## Teil 8 — Umkehr des Vorzugs (D11;  S12) -/

/-- **D11.**  Umkehr:  an angenommenen Kontexturen der andere Wert;  Verwerfung und offen fest. -/
def umkehrRand (θ : Tafel) (p : Ctx) : Option (Fin 3) :=
  match θ p with
  | some v => if Mem v p then some (other p v) else some v
  | none => none

/-- **S12.**  Die Umkehr ist involutiv.  [Q12]  Choice-frei. -/
theorem umkehrRand_involutiv (θ : Tafel) : umkehrRand (umkehrRand θ) = θ := by
  funext p
  have key : ∀ (p : Ctx) (o : Option (Fin 3)),
      (match (match o with | some v => if Mem v p then some (other p v) else some v | none => none) with
        | some v => if Mem v p then some (other p v) else some v
        | none => none) = o := by decide
  exact key p (θ p)

/-- **S12.**  Die Umkehr der Verteilung `w` ist „`w` unten":  die zwei nicht offenen Kontexturen meiden `w`, die
offene bleibt offen.  [Fassung 9, „Der Verbund"]  Choice-frei. -/
theorem umkehrRand_verteilung : ∀ w : Fin 3,
    (∀ p, Mem w p → ∃ v, umkehrRand (verteilung w) p = some v ∧ v ≠ w ∧ Mem v p) ∧
    umkehrRand (verteilung w) (offen w) = none := by
  decide

/-- **D11 auf Vorzügen.** -/
def umkehrVorzug (κ : Ctx → Fin 3) (p : Ctx) : Fin 3 := other p (κ p)

/-- `w` steht unten:  keine Kontextur mit `w` zieht `w` vor. -/
def IsBottom (κ : Ctx → Fin 3) (w : Fin 3) : Prop := ∀ p, Mem w p → κ p ≠ w

instance (κ : Ctx → Fin 3) (w : Fin 3) : Decidable (IsBottom κ w) := inferInstanceAs (Decidable (∀ _, _))

/-- **S12.**  Auf Vorzügen:  oben wird unten, Hierarchie bleibt Hierarchie, Kreis bleibt Kreis.  Choice-frei. -/
theorem umkehrVorzug_spec : ∀ κ : Ctx → Fin 3, IsVorzug κ →
    IsVorzug (umkehrVorzug κ) ∧ (∀ w, IsTop (umkehrVorzug κ) w ↔ IsBottom κ w) ∧
    (Hierarchie (umkehrVorzug κ) ↔ Hierarchie κ) ∧ (Kreis (umkehrVorzug κ) ↔ Kreis κ) := by
  decide

/-! ## Teil 9 — Günthers `[13]` an der Verwerfung (S13) -/

/-- Die Zeile mit dem dritten Wert. -/
theorem kenogramm_third : ∀ p : Ctx, Kenogram.relabel [p.1.1, third p, third p, p.1.2] = [0, 1, 1, 2] := by
  decide

/-- **S13 (K7).**  An einer verworfenen Kontextur `p = {a < b}` hat die Zeile `(a, c, c, b)` mit dem dritten Wert
`c` das Kenogramm `[0,1,1,2]` (Günthers `[13]`);  QUELLENFEST:  Transjunktion, Cybernetic Ontology S. 28.  [K7] -/
theorem kenogramm_verwerfung (θ : Tafel) (p : Ctx) (h : Verwerfung θ p) (v : Fin 3) (hv : θ p = some v) :
    Kenogram.relabel [p.1.1, v, v, p.1.2] = [0, 1, 1, 2] := by
  have : v = third p := by rw [Verwerfung, hv] at h; exact Option.some.inj h
  subst this
  exact kenogramm_third p

/-- **S13, Gegenstück.**  An einer angenommenen Kontextur ist dieselbe Zeile `[0,0,0,1]` oder `[0,1,1,1]`. -/
theorem kenogramm_annahme : ∀ (p : Ctx) (v : Fin 3), Mem v p →
    Kenogram.relabel [p.1.1, v, v, p.1.2] = [0, 0, 0, 1] ∨ Kenogram.relabel [p.1.1, v, v, p.1.2] = [0, 1, 1, 1] := by
  decide

/-! ## Wachen (gemessen mit `#print axioms`, verbatim eingefroren) -/

/-- info: 'Reformulation.Proemial.Randtafel.ctx_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms ctx_cases

/-- info: 'Reformulation.Proemial.Randtafel.forall_ctx' depends on axioms: [propext] -/
#guard_msgs in #print axioms forall_ctx

/-- info: 'Reformulation.Proemial.Randtafel.exists_ctx' depends on axioms: [propext] -/
#guard_msgs in #print axioms exists_ctx

/-- info: 'Reformulation.Proemial.Randtafel.eq_mk3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eq_mk3

/-- info: 'Reformulation.Proemial.Randtafel.forall_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forall_fun

/-- info: 'Reformulation.Proemial.Randtafel.mem_iff_ne_third' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_iff_ne_third

/-- info: 'Reformulation.Proemial.Randtafel.third_offen' depends on axioms: [propext] -/
#guard_msgs in #print axioms third_offen

/-- info: 'Reformulation.Proemial.Randtafel.offen_third' depends on axioms: [propext] -/
#guard_msgs in #print axioms offen_third

/-- info: 'Reformulation.Proemial.Randtafel.third_es' depends on axioms: [propext] -/
#guard_msgs in #print axioms third_es

/-- info: 'Reformulation.Proemial.Randtafel.third_ich' depends on axioms: [propext] -/
#guard_msgs in #print axioms third_ich

/-- info: 'Reformulation.Proemial.Randtafel.third_du' depends on axioms: [propext] -/
#guard_msgs in #print axioms third_du

/-- info: 'Reformulation.Proemial.Randtafel.card_vorzug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_vorzug

/-- info: 'Reformulation.Proemial.Randtafel.card_hierarchie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_hierarchie

/-- info: 'Reformulation.Proemial.Randtafel.card_kreis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_kreis

/-- info: 'Reformulation.Proemial.Randtafel.card_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_G

/-- info: 'Reformulation.Proemial.Randtafel.G_unterschied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms G_unterschied

/-- info: 'Reformulation.Proemial.Randtafel.top_eindeutig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms top_eindeutig

/-- info: 'Reformulation.Proemial.Randtafel.hierarchie_iff_transitiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hierarchie_iff_transitiv

/-- info: 'Reformulation.Proemial.Randtafel.omega_eq_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omega_eq_swap

/-- info: 'Reformulation.Proemial.Randtafel.third_smulCtx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms third_smulCtx

/-- info: 'Reformulation.Proemial.Randtafel.mem_smulCtx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_smulCtx

/-- info: 'Reformulation.Proemial.Randtafel.smulCtx_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms smulCtx_symm

/-- info: 'Reformulation.Proemial.Randtafel.isVorzug_smulV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isVorzug_smulV

/-- info: 'Reformulation.Proemial.Randtafel.isTop_smulV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isTop_smulV

/-- info: 'Reformulation.Proemial.Randtafel.inG_smulV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inG_smulV

/-- info: 'Reformulation.Proemial.Randtafel.omega_G0_G2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_G0_G2

/-- info: 'Reformulation.Proemial.Randtafel.omega_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_ctx

/-- info: 'Reformulation.Proemial.Randtafel.κ0_G0' depends on axioms: [propext] -/
#guard_msgs in #print axioms κ0_G0

/-- info: 'Reformulation.Proemial.Randtafel.traegt_G0_G2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms traegt_G0_G2_iff

/-- info: 'Reformulation.Proemial.Randtafel.zwei_permutationen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms zwei_permutationen

/-- info: 'Reformulation.Proemial.Randtafel.omega_einzig_du' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_einzig_du

/-- info: 'Reformulation.Proemial.Randtafel.deflationaer_normalform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deflationaer_normalform

/--
info: 'Reformulation.Proemial.Randtafel.deflationaer_normalform_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms deflationaer_normalform_finset

/-- info: 'Reformulation.Proemial.Randtafel.bahn_ganz_oder_leer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bahn_ganz_oder_leer

/-- info: 'Reformulation.Proemial.Randtafel.bahn_nicht_eins' does not depend on any axioms -/
#guard_msgs in #print axioms bahn_nicht_eins

/-- info: 'Reformulation.Proemial.Randtafel.kein_festes_element' depends on axioms: [propext] -/
#guard_msgs in #print axioms kein_festes_element

/--
info: 'Reformulation.Proemial.Randtafel.keine_aequivariante_auswahl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms keine_aequivariante_auswahl

/-- info: 'Reformulation.Proemial.Randtafel.forall_platz' does not depend on any axioms -/
#guard_msgs in #print axioms forall_platz

/-- info: 'Reformulation.Proemial.Randtafel.tau_tau' does not depend on any axioms -/
#guard_msgs in #print axioms tau_tau

/-- info: 'Reformulation.Proemial.Randtafel.ctxOf_tau' depends on axioms: [propext] -/
#guard_msgs in #print axioms ctxOf_tau

/-- info: 'Reformulation.Proemial.Randtafel.mem_ctxOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_ctxOf

/-- info: 'Reformulation.Proemial.Randtafel.ctxOf_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms ctxOf_pair

/-- info: 'Reformulation.Proemial.Randtafel.tauStabil_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms tauStabil_iff

/-- info: 'Reformulation.Proemial.Randtafel.card_kern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_kern

/-- info: 'Reformulation.Proemial.Randtafel.card_tauStabil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_tauStabil

/-- info: 'Reformulation.Proemial.Randtafel.card_partiell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_partiell

/-- info: 'Reformulation.Proemial.Randtafel.aless_eine_von_zwei' does not depend on any axioms -/
#guard_msgs in #print axioms aless_eine_von_zwei

/-- info: 'Reformulation.Proemial.Randtafel.aless_partiell' depends on axioms: [propext] -/
#guard_msgs in #print axioms aless_partiell

/-- info: 'Reformulation.Proemial.Randtafel.card_aless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_aless

/-- info: 'Reformulation.Proemial.Randtafel.card_tafel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_tafel

/-- info: 'Reformulation.Proemial.Randtafel.card_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_total

/-- info: 'Reformulation.Proemial.Randtafel.card_ueber_zulassung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_ueber_zulassung

/-- info: 'Reformulation.Proemial.Randtafel.filt_bahn_leer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms filt_bahn_leer

/-- info: 'Reformulation.Proemial.Randtafel.card_ergaenzung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_ergaenzung

/-- info: 'Reformulation.Proemial.Randtafel.ergaenzung_drei' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ergaenzung_drei

/-- info: 'Reformulation.Proemial.Randtafel.verwerfungswert_offen' depends on axioms: [propext] -/
#guard_msgs in #print axioms verwerfungswert_offen

/-- info: 'Reformulation.Proemial.Randtafel.smulP_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms smulP_symm

/-- info: 'Reformulation.Proemial.Randtafel.smulP_symm'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms smulP_symm'

/-- info: 'Reformulation.Proemial.Randtafel.ctxOf_eq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ctxOf_eq_iff

/-- info: 'Reformulation.Proemial.Randtafel.ctxOf_smulP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ctxOf_smulP

/-- info: 'Reformulation.Proemial.Randtafel.smulCtx_symm'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms smulCtx_symm'

/-- info: 'Reformulation.Proemial.Randtafel.zul_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms zul_smul

/-- info: 'Reformulation.Proemial.Randtafel.zul_smul_bild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms zul_smul_bild

/-- info: 'Reformulation.Proemial.Randtafel.filt_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms filt_smul

/-- info: 'Reformulation.Proemial.Randtafel.omega_verteilung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_verteilung

/-- info: 'Reformulation.Proemial.Randtafel.umkehrRand_involutiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms umkehrRand_involutiv

/-- info: 'Reformulation.Proemial.Randtafel.umkehrRand_verteilung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms umkehrRand_verteilung

/-- info: 'Reformulation.Proemial.Randtafel.umkehrVorzug_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms umkehrVorzug_spec

/-- info: 'Reformulation.Proemial.Randtafel.kenogramm_third' depends on axioms: [propext] -/
#guard_msgs in #print axioms kenogramm_third

/-- info: 'Reformulation.Proemial.Randtafel.kenogramm_verwerfung' depends on axioms: [propext] -/
#guard_msgs in #print axioms kenogramm_verwerfung

/-- info: 'Reformulation.Proemial.Randtafel.kenogramm_annahme' depends on axioms: [propext] -/
#guard_msgs in #print axioms kenogramm_annahme

end Reformulation.Proemial.Randtafel
