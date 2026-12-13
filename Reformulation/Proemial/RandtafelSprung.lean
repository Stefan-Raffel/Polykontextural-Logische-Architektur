import Reformulation.Proemial.RandtafelAblauf

/-!
# Proemial.RandtafelSprung — der Sprung von drei auf vier Werte (Lesart O), Phase B oben

STANDALONE, NICHT im Aggregat;  Target `Probes`.  AxiomGate unberührt.  Bau nach
`KorpusRev2/Spec_Instanz_Sprung_drei_auf_vier_Werte_Lesart_O_Phase_B_oben_Modul_RandtafelSprung_09_12_Mathematiker.md`
(Mathematiker, 09.12.2026 19:26;  Architekt 19:25 „Schreibe die Spezifikation für den Bau, Mathematiker.").
Grundlage:  Faden Rev12 Fassung 14 (c41aadfa), Absatz „Der Träger";  Sonden 7, 10, 11 der Instanz;  Horistês HO-213–221.
Konsumiert `Randtafel` und `RandtafelAblauf` (Stand `fb78c0f`);  ändert nichts davon.

**Formalisiert wird der Ort des Schritts, nicht der Wille.**  Der Akt ist ein Parameter (der Wert `u`), wie im Ablauf.

**Zählung:**  Fin.  Fin 3 = {0,1,2}, Fin 4 = {0,1,2,3}.  Es {0,1}, Ich {1,2}, Du {0,2};  ω = Tausch 0 ↔ 2.
π_Du = {{0,2},{1,3}}.

**Marken (Definition ↔ Setzung des Architekten, 09.12.2026):**
* `Oben` (Paarung mit Vorzug an einem Glied):  LESART O, SETZUNG 13:27.
* `spiegel4` = Wirkung von `Equiv.swap 0 2` auf Fin 4 (3 fest):  SETZUNG 13:52.  Die Umkehr `Fin.rev` ist nicht gebaut
  (Sonde 11:  widerspricht ω;  `omega_eindeutig` hier).
* `akt4` — der Akt geschieht oben:  SETZUNG S-d (13:49).
* `Widerstand`:  V1, SETZUNG 10:52;  W1 (Es := e) in `eintritt`.  `eintritt` = E2 „wie im Wollen", SETZUNG 10:48.
  Das Ich wieder öffnen = ρ_vor, SETZUNG 10:34.  Der Wert am Du ungespiegelt = U1, SETZUNG E159.
* Richtung hinauf/hinab:  SETZUNG 13:12.  „Trägt A20-4":  LESART unter S-a bis S-d, beschränkt auf den Schritt 3 → 4.

**Erste Wache.**  Paarungen einer Vierermenge, ihre Stabilisatoren und die Einbettung Fin 3 → Fin 4 sind generische
Mathematik;  Günther-eigen ist davon nichts.  Dass der Sprung A20-4 trägt, ist eine LESART unter den Setzungen S-a bis
S-d (13:49), beschränkt auf den Schritt von drei auf vier Werte;  welche Paare an der Stelle von Günthers vier Relata
stehen, ist offen (13:52, Punkt 2).

**Ertrag oder Benennung (§4 CLAUDE.md, ehrlich vor dem Bau).**  BENENNUNG mit Zählung.
* Die Erkenntnis-Tafeln am Rundenende sind mit und ohne Sprung dieselben vier:  `sprung_aendert_tafeln_nicht` (B5).
  **Der Sprung ändert die Dynamik auf den Tafeln nicht.**
* Der strukturelle Teil:  bei drei Werten gibt es keine zwei disjunkten Kontexturen (`keine_paarung_bei_drei`, A2);  bei
  vier Werten gibt es für das Du genau eine Paarung (`paarung_des_du_eindeutig`, A1), und die disjunkten Paare von
  Kontexturen sind genau die drei Paarungen (`unvermittelt_sind_paarungen`, A3).

**Darstellung.**  `Kontextur4` als Struktur (a < b);  `Paarung` als Struktur aus zwei disjunkten Kontexturen, normiert
(das erste Glied enthält 0);  `Oben` als Struktur (π, k, v) mit Beweisfeldern k ∈ π, v ∈ k.  Aussagen über alle
Permutationen von Fin 4 werden über deren vier Werte entschieden (`decForallPerm4`):  choice-frei, ohne `Fintype` der
Permutationsgruppe.  Die benannten Permutationen (`σ02`, `σ13`) sind von Hand gebaut;  `σ02_eq_swap` ist die Brücke zu
`Equiv.swap 0 2`, wie `omega_eq_swap` im Modul `Randtafel`.

**Axiomprofile (gemessen, Wachen am Dateiende).**  `Classical.choice` geht an genau zwei Stellen ein:  `σ02_eq_swap`
und `omega_eindeutig_swap` — über `Equiv.swap` (Fallstrick 10, zweite Verschärfung;  wie `omega_eq_swap` im Modul
`Randtafel`).  Alle übrigen Sätze sind choice-frei (`[propext]` oder `[propext, Quot.sound]`);  die Aussagen über alle
Permutationen laufen über `decForallPerm4`, nicht über `Fintype (Equiv.Perm (Fin 4))`.  Gleichheit von Permutationen
wird punktweise entschieden und über `Equiv.ext` gehoben (`perm_eq_iff`).

**Was die Darstellung festlegt (zu melden, nicht zu glätten).**
* `hinauf` nimmt den Vorzug mit seinem Beleg (`VorzugDu = {d // Mem d du}`);  `hinauf 0`, `hinauf 2` heißen `hinauf d0`,
  `hinauf d2`.  `spiegel4_hinauf` (A9) steht mit `ωDu d` (ω auf den Vorzügen am Du).
* `omega_eindeutig` (A8) nennt die Permutation als `σ02`;  `omega_eindeutig_swap` nennt sie als `Equiv.swap 0 2`.
* `stab_piDu` (A5) nennt die acht Permutationen an ihren Werten (g 0, g 1, g 2, g 3) und zählt sie (`zaehle`:
  24 insgesamt, 8 im Stabilisator, 4 tauschend).
* `duVorzug` ist `Option`-wertig;  `rundeBoben` trägt am Du `none` ein, wo das Du offen oder sein Wert kein Vorzug ist.
* `sprung_aendert_tafeln_nicht` (B5) verlangt u am Du (`Mem u du`), wie DB7.  Ohne diese Bedingung fällt die Gleichung
  (u = 1:  `akt4` lässt das Element stehen, am Du steht dann ω d und nicht u) — gemessen als Gegenprobe beim Bau.
* `keine_paarung_bei_fuenf` in eigener Form:  vier Werte schöpfen Fin 5 nie aus (kein `Paarung` über `Fin n`).

**Teil C (Nachtrag 13.12.2026, Spec des Mathematikers 16:29).**  Spiegelfestigkeit:  keine Tafel mit offenem Ich oder
offenem Es ist ihr eigenes Spiegelbild;  spiegelfest mit genau einer offenen Kontextur sind genau die Eintrittstafeln,
eigentlich davon zwei.  Zehn Sätze, alle `[propext, Quot.sound]`.  Marken und Vorbehalt im Kopf von Teil C.

Kein `sorry`, kein `axiom`, kein `native_decide`, kein `: True`-Feld.
-/

namespace Reformulation.Proemial.RandtafelSprung

open Reformulation.Proemial.Randtafel Reformulation.Proemial.RandtafelAblauf

/-! ## Teil A — der Sprung (Struktur) -/

/-- Jedes Element von Fin 4 ist 0, 1, 2 oder 3.  Choice-frei. -/
theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide

/-- **DA1.**  Die zweielementigen Teilmengen von Fin 4, als geordnetes Paar a < b (sechs). -/
@[ext] structure Kontextur4 where
  a : Fin 4
  b : Fin 4
  lt : a < b
deriving DecidableEq

/-- `x` liegt in der Kontextur `k`. -/
def Mem4 (x : Fin 4) (k : Kontextur4) : Prop := x = k.a ∨ x = k.b

instance (x : Fin 4) (k : Kontextur4) : Decidable (Mem4 x k) := inferInstanceAs (Decidable (_ ∨ _))

theorem forall_kontextur4 {P : Kontextur4 → Prop} :
    (∀ k, P k) ↔ ∀ a b : Fin 4, ∀ h : a < b, P ⟨a, b, h⟩ :=
  ⟨fun h _ _ _ => h _, fun h k => h k.a k.b k.lt⟩

instance (priority := high) decForallKontextur4 (P : Kontextur4 → Prop) [DecidablePred P] :
    Decidable (∀ k, P k) :=
  decidable_of_iff _ forall_kontextur4.symm

/-- Die sechs Kontexturen bei vier Werten. -/
def k01 : Kontextur4 := ⟨0, 1, by decide⟩
def k02 : Kontextur4 := ⟨0, 2, by decide⟩
def k03 : Kontextur4 := ⟨0, 3, by decide⟩
def k12 : Kontextur4 := ⟨1, 2, by decide⟩
def k13 : Kontextur4 := ⟨1, 3, by decide⟩
def k23 : Kontextur4 := ⟨2, 3, by decide⟩

/-- Jede Kontextur bei vier Werten ist eine der sechs. -/
theorem kontextur4_cases (k : Kontextur4) : k = k01 ∨ k = k02 ∨ k = k03 ∨ k = k12 ∨ k = k13 ∨ k = k23 := by
  revert k; decide

/-- Zwei Kontexturen haben keinen Wert gemeinsam. -/
def Disj4 (k l : Kontextur4) : Prop := ∀ x : Fin 4, ¬ (Mem4 x k ∧ Mem4 x l)

instance (k l : Kontextur4) : Decidable (Disj4 k l) := inferInstanceAs (Decidable (∀ _, _))

theorem Disj4.symm {k l : Kontextur4} (h : Disj4 k l) : Disj4 l k := fun x hx => h x ⟨hx.2, hx.1⟩

/-- **DA2.**  Paarung:  zwei disjunkte Kontexturen;  sie schöpfen Fin 4 aus (`paarung_deckt`).  Normiert:  das erste
Glied enthält 0. -/
@[ext] structure Paarung where
  g1 : Kontextur4
  g2 : Kontextur4
  disj : Disj4 g1 g2
  norm : g1.a = 0
deriving DecidableEq

theorem forall_paarung {P : Paarung → Prop} :
    (∀ π, P π) ↔ ∀ g1 g2 : Kontextur4, ∀ h1 : Disj4 g1 g2, ∀ h2 : g1.a = 0, P ⟨g1, g2, h1, h2⟩ :=
  ⟨fun h _ _ _ _ => h _, fun h π => h π.g1 π.g2 π.disj π.norm⟩

instance (priority := high) decForallPaarung (P : Paarung → Prop) [DecidablePred P] : Decidable (∀ π, P π) :=
  decidable_of_iff _ forall_paarung.symm

/-- `k` ist Glied der Paarung `π`. -/
def Glied (k : Kontextur4) (π : Paarung) : Prop := k = π.g1 ∨ k = π.g2

instance (k : Kontextur4) (π : Paarung) : Decidable (Glied k π) := inferInstanceAs (Decidable (_ ∨ _))

/-- Eine Paarung schöpft Fin 4 aus. -/
theorem paarung_deckt : ∀ (π : Paarung) (x : Fin 4), Mem4 x π.g1 ∨ Mem4 x π.g2 := by decide

/-- Die Paarung des Du. -/
def piDu : Paarung := ⟨k02, k13, by decide, rfl⟩
def piEs : Paarung := ⟨k01, k23, by decide, rfl⟩
def piIch : Paarung := ⟨k03, k12, by decide, rfl⟩

/-- Jede Paarung ist eine der drei. -/
theorem paarung_cases (π : Paarung) : π = piEs ∨ π = piDu ∨ π = piIch := by revert π; decide

/-- **DA3.**  Die Einbettung Fin 3 → Fin 4 (0, 1, 2 fest). -/
def heb (d : Fin 3) : Fin 4 := d.castSucc

/-- **DA3.**  Die Hebung der drei Kontexturen:  Es ↦ {0,1}, Ich ↦ {1,2}, Du ↦ {0,2}. -/
def hebK (p : Ctx) : Kontextur4 := ⟨heb p.1.1, heb p.1.2, Fin.castSucc_lt_castSucc_iff.mpr p.2⟩

/-- **DA4.**  Oben:  eine Paarung mit Vorzug an einem Glied, (π, k, v) mit k ∈ π und v ∈ k.  LESART O (SETZUNG 13:27). -/
@[ext] structure Oben where
  π : Paarung
  k : Kontextur4
  v : Fin 4
  glied : Glied k π
  mem : Mem4 v k
deriving DecidableEq

/-- Die Vorzüge am Du. -/
abbrev VorzugDu := {d : Fin 3 // Mem d du}

theorem forall_vorzugDu {P : VorzugDu → Prop} : (∀ d, P d) ↔ ∀ d : Fin 3, ∀ h : Mem d du, P ⟨d, h⟩ :=
  ⟨fun h _ _ => h _, fun h d => h d.1 d.2⟩

instance (priority := high) decForallVorzugDu (P : VorzugDu → Prop) [DecidablePred P] : Decidable (∀ d, P d) :=
  decidable_of_iff _ forall_vorzugDu.symm

theorem heb_mem_k02 (d : VorzugDu) : Mem4 (heb d.1) k02 := by
  obtain ⟨d, h⟩ := d
  revert d; decide

/-- **DA5.**  hinauf:  zu einem Vorzug d am Du das Element (π_Du, {0,2}, d) von `Oben`. -/
def hinauf (d : VorzugDu) : Oben := ⟨piDu, k02, heb d.1, Or.inl rfl, heb_mem_k02 d⟩

/-- **DA6.**  Nur die Paarung (Lesart P, die Invariante). -/
def vergiss (x : Oben) : Paarung := x.π

/-- Zurück aus Fin 4 nach Fin 3:  die Kontextur, deren Hebung `k` ist. -/
def unhebK (k : Kontextur4) : Option Ctx :=
  if k = hebK es then some es else if k = hebK ich then some ich else if k = hebK du then some du else none

/-- Zurück aus Fin 4 nach Fin 3:  ein Wert unter 3. -/
def unheb (v : Fin 4) : Option (Fin 3) := if h : v.val < 3 then some ⟨v.val, h⟩ else none

/-- **DA7.**  hinab:  Wert 3 streichen.  Ist das Glied die Hebung einer Kontextur p und liegt v unter 3, so
`some (p, v)`, sonst `none`. -/
def hinab (x : Oben) : Option (Ctx × Fin 3) :=
  match unhebK x.k, unheb x.v with
  | some p, some w => some (p, w)
  | _, _ => none

/-! ### DA8 — die Wirkung von `Equiv.Perm (Fin 4)` -/

/-- Wirkung auf eine Kontextur (das Bild, der Größe nach geordnet). -/
def smulK (g : Equiv.Perm (Fin 4)) (k : Kontextur4) : Kontextur4 :=
  if h : g k.a < g k.b then ⟨g k.a, g k.b, h⟩
  else ⟨g k.b, g k.a, lt_of_le_of_ne (not_lt.mp h) (fun e => k.lt.ne (g.injective e).symm)⟩

theorem mem_smulK (g : Equiv.Perm (Fin 4)) (k : Kontextur4) (y : Fin 4) :
    Mem4 y (smulK g k) ↔ Mem4 (g.symm y) k := by
  have key : Mem4 y (smulK g k) ↔ y = g k.a ∨ y = g k.b := by
    unfold smulK Mem4; split_ifs
    · exact Iff.rfl
    · exact Or.comm
  rw [key]; unfold Mem4
  constructor
  · rintro (h | h) <;> [exact Or.inl (by rw [h, Equiv.symm_apply_apply]); exact Or.inr (by rw [h, Equiv.symm_apply_apply])]
  · rintro (h | h) <;> [exact Or.inl (by rw [← h, Equiv.apply_symm_apply]); exact Or.inr (by rw [← h, Equiv.apply_symm_apply])]

theorem a_eq_zero_of_mem {k : Kontextur4} (h : Mem4 0 k) : k.a = 0 := by
  rcases h with h | h
  · exact h.symm
  · exact absurd (h ▸ k.lt) (Fin.not_lt_zero _)

theorem disj_smulK (g : Equiv.Perm (Fin 4)) {k l : Kontextur4} (h : Disj4 k l) : Disj4 (smulK g k) (smulK g l) :=
  fun x hx => h (g.symm x) ⟨(mem_smulK g k x).mp hx.1, (mem_smulK g l x).mp hx.2⟩

/-- Wirkung auf eine Paarung (die Bilder der Glieder, normiert). -/
def smulP (g : Equiv.Perm (Fin 4)) (π : Paarung) : Paarung :=
  if h : (smulK g π.g1).a = 0 then ⟨smulK g π.g1, smulK g π.g2, disj_smulK g π.disj, h⟩
  else ⟨smulK g π.g2, smulK g π.g1, (disj_smulK g π.disj).symm, by
    rcases paarung_deckt π (g.symm 0) with h1 | h2
    · exact absurd (a_eq_zero_of_mem ((mem_smulK g _ 0).mpr h1)) h
    · exact a_eq_zero_of_mem ((mem_smulK g _ 0).mpr h2)⟩

theorem glied_smulP (g : Equiv.Perm (Fin 4)) {k : Kontextur4} {π : Paarung} (h : Glied k π) :
    Glied (smulK g k) (smulP g π) := by
  unfold smulP Glied
  split_ifs <;> rcases h with rfl | rfl <;> simp

/-- Wirkung auf `Oben`. -/
def smulO (g : Equiv.Perm (Fin 4)) (x : Oben) : Oben :=
  ⟨smulP g x.π, smulK g x.k, g x.v, glied_smulP g x.glied, (mem_smulK g x.k (g x.v)).mpr (by simpa using x.mem)⟩

/-! ### Permutationen von Fin 4 über ihre vier Werte (choice-frei) -/

/-- Eine Abbildung Fin 4 → Fin 4 aus ihren vier Werten. -/
def tupF (a b c d : Fin 4) (x : Fin 4) : Fin 4 := if x = 0 then a else if x = 1 then b else if x = 2 then c else d

/-- Ihre Umkehrung, gesucht. -/
def invF (a b c _d : Fin 4) (y : Fin 4) : Fin 4 := if a = y then 0 else if b = y then 1 else if c = y then 2 else 3

/-- Vier paarweise verschiedene Werte. -/
def Gueltig (a b c d : Fin 4) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Fin 4) : Decidable (Gueltig a b c d) := inferInstanceAs (Decidable (_ ∧ _))

theorem invF_tupF : ∀ a b c d : Fin 4, Gueltig a b c d → ∀ x, invF a b c d (tupF a b c d x) = x := by decide
theorem tupF_invF : ∀ a b c d : Fin 4, Gueltig a b c d → ∀ y, tupF a b c d (invF a b c d y) = y := by decide

/-- Die Permutation zu vier verschiedenen Werten. -/
def permVon (a b c d : Fin 4) (h : Gueltig a b c d) : Equiv.Perm (Fin 4) where
  toFun := tupF a b c d
  invFun := invF a b c d
  left_inv := invF_tupF a b c d h
  right_inv := tupF_invF a b c d h

theorem gueltig_perm (g : Equiv.Perm (Fin 4)) : Gueltig (g 0) (g 1) (g 2) (g 3) :=
  ⟨g.injective.ne (by decide), g.injective.ne (by decide), g.injective.ne (by decide),
   g.injective.ne (by decide), g.injective.ne (by decide), g.injective.ne (by decide)⟩

theorem perm_eq_permVon (g : Equiv.Perm (Fin 4)) : g = permVon (g 0) (g 1) (g 2) (g 3) (gueltig_perm g) := by
  apply Equiv.ext
  intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> rfl

theorem forall_perm4 {P : Equiv.Perm (Fin 4) → Prop} :
    (∀ g, P g) ↔ ∀ a b c d : Fin 4, ∀ h : Gueltig a b c d, P (permVon a b c d h) :=
  ⟨fun h _ _ _ _ _ => h _, fun h g => by rw [perm_eq_permVon g]; exact h _ _ _ _ _⟩

theorem exists_perm4 {P : Equiv.Perm (Fin 4) → Prop} :
    (∃ g, P g) ↔ ∃ a b c d : Fin 4, ∃ h : Gueltig a b c d, P (permVon a b c d h) :=
  ⟨fun ⟨g, hg⟩ => ⟨_, _, _, _, gueltig_perm g, by rw [← perm_eq_permVon g]; exact hg⟩,
   fun ⟨_, _, _, _, h, hP⟩ => ⟨_, hP⟩⟩

/-- `∀ g : Equiv.Perm (Fin 4)` über die vier Werte entschieden:  choice-frei, ohne `Fintype` der Gruppe. -/
instance (priority := high) decForallPerm4 (P : Equiv.Perm (Fin 4) → Prop) [DecidablePred P] :
    Decidable (∀ g, P g) :=
  decidable_of_iff _ forall_perm4.symm

instance (priority := high) decExistsPerm4 (P : Equiv.Perm (Fin 4) → Prop) [DecidablePred P] :
    Decidable (∃ g, P g) :=
  decidable_of_iff _ exists_perm4.symm

/-- `g` hat die Werte (a, b, c, d) an 0, 1, 2, 3. -/
def IstPerm (g : Equiv.Perm (Fin 4)) (a b c d : Fin 4) : Prop := g 0 = a ∧ g 1 = b ∧ g 2 = c ∧ g 3 = d

instance (g : Equiv.Perm (Fin 4)) (a b c d : Fin 4) : Decidable (IstPerm g a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- (0 2), 3 fest:  die Spiegelung bei vier Werten (SETZUNG 13:52). -/
def σ02 : Equiv.Perm (Fin 4) := permVon 2 1 0 3 (by decide)
/-- (1 3), 0 und 2 fest. -/
def σ13 : Equiv.Perm (Fin 4) := permVon 0 3 2 1 (by decide)

/-- Die Brücke zu Mathlib:  `σ02` ist `Equiv.swap 0 2`. -/
theorem σ02_eq_swap : σ02 = Equiv.swap 0 2 := by
  apply Equiv.ext; intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

/-- **DA8.**  Die Spiegelung bei vier Werten:  die Wirkung von (0 2). -/
def spiegel4 (x : Oben) : Oben := smulO σ02 x

/-- **DA9.**  Der Akt oben:  ersetzt den Vorzug am Glied durch u, für u im Glied (SETZUNG S-d). -/
def akt4 (x : Oben) (u : Fin 4) : Oben := if h : Mem4 u x.k then { x with v := u, mem := h } else x


/-! ### Weitere Entscheidungsinstanzen und Zählhilfen -/

theorem exists_kontextur4 {P : Kontextur4 → Prop} :
    (∃ k, P k) ↔ ∃ a b : Fin 4, ∃ h : a < b, P ⟨a, b, h⟩ :=
  ⟨fun ⟨k, hk⟩ => ⟨k.a, k.b, k.lt, hk⟩, fun ⟨_, _, _, hP⟩ => ⟨_, hP⟩⟩

instance (priority := high) decExistsKontextur4 (P : Kontextur4 → Prop) [DecidablePred P] :
    Decidable (∃ k, P k) :=
  decidable_of_iff _ exists_kontextur4.symm

theorem exists_paarung {P : Paarung → Prop} :
    (∃ π, P π) ↔ ∃ g1 g2 : Kontextur4, ∃ h1 : Disj4 g1 g2, ∃ h2 : g1.a = 0, P ⟨g1, g2, h1, h2⟩ :=
  ⟨fun ⟨π, hπ⟩ => ⟨π.g1, π.g2, π.disj, π.norm, hπ⟩, fun ⟨_, _, _, _, hP⟩ => ⟨_, hP⟩⟩

instance (priority := high) decExistsPaarung (P : Paarung → Prop) [DecidablePred P] : Decidable (∃ π, P π) :=
  decidable_of_iff _ exists_paarung.symm

/-- Die fünfzehn ungeordneten Paare verschiedener Kontexturen bei vier Werten, ausgeschrieben. -/
def paareK : List (Kontextur4 × Kontextur4) :=
  [(k01, k02), (k01, k03), (k01, k12), (k01, k13), (k01, k23),
   (k02, k03), (k02, k12), (k02, k13), (k02, k23),
   (k03, k12), (k03, k13), (k03, k23),
   (k12, k13), (k12, k23),
   (k13, k23)]

/-- Die vier Werte von Fin 4 als Liste (für die Zählung über Permutationen). -/
def fin4L : List (Fin 4) := [0, 1, 2, 3]

/-- Zahl der Permutationen von Fin 4 mit der Eigenschaft `P`, über die vier Werte gezählt. -/
def zaehle (P : Equiv.Perm (Fin 4) → Prop) [DecidablePred P] : ℕ :=
  (fin4L.flatMap fun a => fin4L.flatMap fun b => fin4L.flatMap fun c => fin4L.flatMap fun d =>
    if h : Gueltig a b c d then (if P (permVon a b c d h) then [()] else []) else []).length

/-- Gleichheit von Permutationen, punktweise. -/
theorem perm_eq_iff (g h : Equiv.Perm (Fin 4)) : g = h ↔ ∀ x, g x = h x :=
  ⟨fun e _ => e ▸ rfl, Equiv.ext⟩

/-- Die zwei Vorzüge am Du. -/
def d0 : VorzugDu := ⟨0, by decide⟩
def d2 : VorzugDu := ⟨2, by decide⟩

/-- ω auf den Vorzügen am Du. -/
def ωDu (d : VorzugDu) : VorzugDu := ⟨ω d.1, by obtain ⟨d, h⟩ := d; revert d; decide⟩

/-! ### Die Sätze A1–A12 -/

/-- **A1.**  Genau eine Paarung enthält {0,2}, nämlich `piDu`;  ihr anderes Glied ist das Komplement {1,3}.
[Sonde 10 S1;  HO-217] -/
theorem paarung_des_du_eindeutig :
    (∀ π : Paarung, Glied k02 π ↔ π = piDu) ∧ piDu.g1 = k02 ∧ piDu.g2 = k13 ∧
      ∀ x : Fin 4, Mem4 x k13 ↔ ¬ Mem4 x k02 := by
  decide

/-- **A2.**  Je zwei verschiedene Kontexturen von Fin 3 teilen einen Wert;  zwei disjunkte Kontexturen gibt es dort
nicht.  [Sonde 10 A2, `regelA_drei`] -/
theorem keine_paarung_bei_drei :
    (∀ p q : Ctx, p ≠ q → ∃ v : Fin 3, Mem v p ∧ Mem v q) ∧
      ¬ ∃ p q : Ctx, ∀ v : Fin 3, ¬ (Mem v p ∧ Mem v q) := by
  decide

/-- **A3.**  Bei vier Werten sind die disjunkten Paare von Kontexturen genau die drei Paarungen:  von den fünfzehn
Paaren verschiedener Kontexturen sind 12 vermittelt und 3 unvermittelt.  [Sonde 10 M1] -/
theorem unvermittelt_sind_paarungen :
    (∀ k l : Kontextur4, Disj4 k l ↔ ∃ π : Paarung, (k = π.g1 ∧ l = π.g2) ∨ (k = π.g2 ∧ l = π.g1)) ∧
      (∀ π : Paarung, π = piEs ∨ π = piDu ∨ π = piIch) ∧
      (∀ k l : Kontextur4, k ≠ l → paareK.any (fun p => decide ((p.1 = k ∧ p.2 = l) ∨ (p.1 = l ∧ p.2 = k))) = true) ∧
      paareK.length = 15 ∧
      (paareK.filter (fun p => decide (¬ Disj4 p.1 p.2))).length = 12 ∧
      (paareK.filter (fun p => decide (Disj4 p.1 p.2))).length = 3 := by
  decide

/-- **A4.**  `hinauf` ist injektiv auf den zwei Vorzügen.  [Sonde 10 K1;  K6 (i)] -/
theorem hinauf_injektiv : ∀ d d' : VorzugDu, hinauf d = hinauf d' → d = d' := by decide

/-- **A4.**  `vergiss ∘ hinauf` ist konstant `piDu`.  [K6 (ii)] -/
theorem vergiss_hinauf_konstant (d : VorzugDu) : vergiss (hinauf d) = piDu := rfl

/-- **A5.**  Der Stabilisator von `piDu` in Sym(4):  genau acht Permutationen, hier an ihren Werten (g 0, g 1, g 2, g 3)
genannt;  genau vier davon tauschen die Glieder.  Eichung der Zählung:  24 Permutationen insgesamt.
[Sonde 10, `stab_pi_du`;  S-a] -/
theorem stab_piDu :
    (∀ g : Equiv.Perm (Fin 4), smulP g piDu = piDu ↔
        IstPerm g 0 1 2 3 ∨ IstPerm g 2 1 0 3 ∨ IstPerm g 0 3 2 1 ∨ IstPerm g 2 3 0 1 ∨
        IstPerm g 1 0 3 2 ∨ IstPerm g 3 2 1 0 ∨ IstPerm g 1 2 3 0 ∨ IstPerm g 3 0 1 2) ∧
      (∀ g : Equiv.Perm (Fin 4), (smulP g piDu = piDu ∧ smulK g k02 = k13) ↔
        IstPerm g 1 0 3 2 ∨ IstPerm g 3 2 1 0 ∨ IstPerm g 1 2 3 0 ∨ IstPerm g 3 0 1 2) ∧
      zaehle (fun _ => True) = 24 ∧
      zaehle (fun g => smulP g piDu = piDu) = 8 ∧
      zaehle (fun g => smulP g piDu = piDu ∧ smulK g k02 = k13) = 4 := by
  decide

/-- Hilfsform zu A6, punktweise und entscheidbar. -/
theorem stab_hinauf_punktweise :
    ∀ g : Equiv.Perm (Fin 4),
      (smulO g (hinauf d0) = hinauf d0 ↔ (∀ x, g x = (1 : Equiv.Perm (Fin 4)) x) ∨ ∀ x, g x = σ13 x) ∧
      (smulO g (hinauf d2) = hinauf d2 ↔ (∀ x, g x = (1 : Equiv.Perm (Fin 4)) x) ∨ ∀ x, g x = σ13 x) := by
  decide

/-- **A6.**  Der Stabilisator von `hinauf 0` in Sym(4) ist {id, (1 3)};  ebenso der von `hinauf 2`.  Kein Element
tauscht die Glieder:  beide Glieder von `piDu` bleiben fest.  [HO-215;  S-b] -/
theorem stab_hinauf :
    (∀ g : Equiv.Perm (Fin 4), smulO g (hinauf d0) = hinauf d0 ↔ g = 1 ∨ g = σ13) ∧
      (∀ g : Equiv.Perm (Fin 4), smulO g (hinauf d2) = hinauf d2 ↔ g = 1 ∨ g = σ13) ∧
      (smulK 1 k02 = k02 ∧ smulK 1 k13 = k13) ∧ (smulK σ13 k02 = k02 ∧ smulK σ13 k13 = k13) := by
  refine ⟨fun g => ?_, fun g => ?_, by decide, by decide⟩
  · rw [perm_eq_iff, perm_eq_iff]; exact (stab_hinauf_punktweise g).1
  · rw [perm_eq_iff, perm_eq_iff]; exact (stab_hinauf_punktweise g).2

/-- **A7.**  Es gibt ein Element, das `piDu` und beide Glieder festhält und `hinauf 0` auf `hinauf 2` abbildet:
die Faser von `vergiss` trägt keine Auszeichnung.  Der Zeuge ist (0 2).  [Sonde 10 K1 (iii)] -/
theorem faser_ohne_auszeichnung :
    ∃ g : Equiv.Perm (Fin 4), smulP g piDu = piDu ∧ smulK g k02 = k02 ∧ smulK g k13 = k13 ∧
      smulO g (hinauf d0) = hinauf d2 :=
  ⟨σ02, by decide⟩

/-- `g` wirkt auf die gehobenen Kontexturen samt Werten wie ω auf Es, Ich, Du. -/
def WieOmega (g : Equiv.Perm (Fin 4)) : Prop :=
  (∀ v : Fin 3, g (heb v) = heb (ω v)) ∧ ∀ p : Ctx, smulK g (hebK p) = hebK (smulCtx ω p)

instance (g : Equiv.Perm (Fin 4)) : Decidable (WieOmega g) := inferInstanceAs (Decidable (_ ∧ _))

/-- Hilfsform zu A8, punktweise und entscheidbar. -/
theorem omega_eindeutig_punktweise : ∀ g : Equiv.Perm (Fin 4), WieOmega g ↔ ∀ x, g x = σ02 x := by decide

/-- **A8.**  Genau eine Permutation von Fin 4 wirkt auf `hebK es`, `hebK ich`, `hebK du` samt Werten wie ω:  es ist
(0 2) = `σ02` (= `Equiv.swap 0 2`, `σ02_eq_swap`).  Sie hält 3 fest, hält beide Glieder von `piDu` fest und tauscht
sie nicht.  [Sonde 11, `omega_gegen_tausch`;  SETZUNG 13:52] -/
theorem omega_eindeutig :
    (∀ g : Equiv.Perm (Fin 4), WieOmega g ↔ g = σ02) ∧ σ02 3 = 3 ∧
      smulK σ02 k02 = k02 ∧ smulK σ02 k13 = k13 ∧ smulP σ02 piDu = piDu := by
  refine ⟨fun g => ?_, by decide, by decide, by decide, by decide⟩
  rw [perm_eq_iff]; exact omega_eindeutig_punktweise g

/-- **A8, in Mathlibs Namen.**  Die eine Permutation ist `Equiv.swap 0 2`. -/
theorem omega_eindeutig_swap (g : Equiv.Perm (Fin 4)) : WieOmega g ↔ g = Equiv.swap 0 2 := by
  rw [← σ02_eq_swap]; exact omega_eindeutig.1 g

/-- **A9.**  `spiegel4 (hinauf d) = hinauf (ω d)`:  die Spiegelung bleibt im Bild von `hinauf`. -/
theorem spiegel4_hinauf : ∀ d : VorzugDu, spiegel4 (hinauf d) = hinauf (ωDu d) := by decide

/-- **A10.**  `hinab (hinauf d) = some (du, d)`.  [Sonde 10 S3, Lesart O] -/
theorem hinab_hinauf : ∀ d : VorzugDu, hinab (hinauf d) = some (du, d.1) := by decide

/-- **A11.**  Für jedes Element von `Oben` mit Paarung `piDu` und Glied {1,3} ist `hinab = none`:  das zweite Glied
geht beim Abstieg verloren.  [E162, schwache Lesart] -/
theorem zweites_glied_verloren (x : Oben) (_hπ : x.π = piDu) (hk : x.k = k13) : hinab x = none := by
  have h : unhebK k13 = none := by decide
  unfold hinab
  rw [hk, h]

/-- **A12.**  Für u am Du:  `hinab (akt4 (spiegel4 (hinauf d)) u) = some (du, u)`.  Der Aktwert kommt ungespiegelt
zurück (U1, SETZUNG E159). -/
theorem akt_dann_hinab :
    ∀ d : VorzugDu, ∀ u : Fin 3, Mem u du → hinab (akt4 (spiegel4 (hinauf d)) (heb u)) = some (du, u) := by
  decide

/-- **Zusatz (Erwartung der Spec, eigene Form).**  Bei fünf Werten gibt es keine Paarung:  vier Werte – zwei
Kontexturen – schöpfen Fin 5 nie aus. -/
theorem keine_paarung_bei_fuenf : ∀ a b c d : Fin 5, ∃ x : Fin 5, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by decide

/-! ## Teil B — Phase B in der Zeit, mit dem Sprung -/

/-- **DB1.**  Widerstand der Welt:  am Es steht nicht `e`.  (SETZUNG 10:52, V1.) -/
def Widerstand (θ : Tafel) (e : Fin 3) : Prop := θ es ≠ some e

instance (θ : Tafel) (e : Fin 3) : Decidable (Widerstand θ e) := inferInstanceAs (Decidable (¬ _))

/-- **DB2.**  Eintritt:  Es := e (W1);  Du öffnen;  Ich := ω e.  (SETZUNG 10:48, E2 „wie im Wollen".) -/
def eintritt (θ : Tafel) (e : Fin 3) : Tafel :=
  Function.update (Function.update (Function.update θ es (some e)) du none) ich (some (ω e))

/-- **DB3.**  Runde B:  `eintritt`, dann `upd` am Du mit u (U1), dann das Ich wieder öffnen (ρ_vor, SETZUNG 10:34). -/
def rundeB (θ : Tafel) (e u : Fin 3) : Tafel := Function.update (upd (eintritt θ e) du u) ich none

/-- **DB4.**  Der Wert am Du (`none`, wo das Du offen ist). -/
def duVorzug (θ : Tafel) : Option (Fin 3) := θ du

/-- `hinauf`, wo der Wert ein Vorzug am Du ist. -/
def hinaufOpt (d : Fin 3) : Option Oben := if h : Mem d du then some (hinauf ⟨d, h⟩) else none

/-- Der Du-Wert über den Sprung:  hinauf, spiegeln, Akt oben, hinab. -/
def duNachSprung (θ : Tafel) (u : Fin 3) : Option (Fin 3) :=
  ((duVorzug θ).bind hinaufOpt).bind fun x => (hinab (akt4 (spiegel4 x) (heb u))).map Prod.snd

/-- **DB5.**  Runde B oben:  wie `rundeB`, aber der Du-Wert läuft über den Sprung, und das Ergebnis wird am Du
eingetragen.  (SETZUNG S-d.) -/
def rundeBoben (θ : Tafel) (e u : Fin 3) : Tafel :=
  Function.update (Function.update (eintritt θ e) du (duNachSprung θ u)) ich none

/-- **DB6.**  Runde V1:  bei Widerstand die Runde B oben, sonst die Runde des Ablaufs. -/
def rundeV1 (θ : Tafel) (e v u : Fin 3) : Tafel := if Widerstand θ e then rundeBoben θ e u else runde θ v

/-- **DB7.**  Erreichbar unter V1, ab `verteilung 0`. -/
inductive ErreichbarV1 : Tafel → Prop
  | start : ErreichbarV1 (verteilung 0)
  | schritt {θ : Tafel} (e v u : Fin 3) :
      ErreichbarV1 θ → Mem e es → Mem v es → Mem u du → ErreichbarV1 (rundeV1 θ e v u)

/-- (0, ⊥, 2). -/
def t02 : Tafel := mk3 (some 0) none (some 2)
/-- (1, ⊥, 2). -/
def t12 : Tafel := mk3 (some 1) none (some 2)

/-- Die vier Tafeln, in entscheidbarer Form:  Es 0 oder 1, Ich offen, Du 0 oder 2. -/
def VierW (θ : Tafel) : Prop :=
  (θ es = some 0 ∨ θ es = some 1) ∧ θ ich = none ∧ (θ du = some 0 ∨ θ du = some 2)

instance (θ : Tafel) : Decidable (VierW θ) := inferInstanceAs (Decidable (_ ∧ _))

theorem vierW_iff (θ : Tafel) : VierW θ ↔ θ = verteilung 0 ∨ θ = gemischt ∨ θ = t02 ∨ θ = t12 := by
  constructor
  · rintro ⟨h1 | h1, h2, h3 | h3⟩
    · exact Or.inl ((tafel_eq_iff _ _).mpr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ((tafel_eq_iff _ _).mpr ⟨h1, h2, h3⟩)))
    · exact Or.inr (Or.inl ((tafel_eq_iff _ _).mpr ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ((tafel_eq_iff _ _).mpr ⟨h1, h2, h3⟩)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem vierW_schritt :
    ∀ θ : Tafel, VierW θ → ∀ e v u : Fin 3, Mem e es → Mem v es → Mem u du → VierW (rundeV1 θ e v u) := by
  decide

theorem erreichbarV1_vierW {θ : Tafel} (h : ErreichbarV1 θ) : VierW θ := by
  induction h with
  | start => decide
  | schritt e v u _ he hv hu ih => exact vierW_schritt _ ih e v u he hv hu

/-- **B1.**  Aus (a, ⊥, d) mit Widerstand gibt e = 1 die Tafel `verteilung 1` = (1,1,⊥), e = 0 die Tafel (0,2,⊥).
[Sonde 7 A2, `a2_w1`] -/
theorem eintritt_tafeln (a d : Fin 3) :
    (Widerstand (mk3 (some a) none (some d)) 1 → eintritt (mk3 (some a) none (some d)) 1 = verteilung 1) ∧
      (Widerstand (mk3 (some a) none (some d)) 0 →
        eintritt (mk3 (some a) none (some d)) 0 = mk3 (some 0) (some 2) none) := by
  simp only [tafel_eq_iff]
  revert a d; decide

/-- **B2.**  Für θ = (a, ⊥, d) ist `rundeB θ e u` = (e, ⊥, u).  [Sonde 7] -/
theorem rundeB_form (a d e u : Fin 3) :
    rundeB (mk3 (some a) none (some d)) e u = mk3 (some e) none (some u) := by
  rw [tafel_eq_iff]
  revert a d e u; decide

/-- **B3.**  Ohne Widerstand ist `rundeV1 θ e v u = runde θ v`:  der bestehende Ablauf bleibt unberührt. -/
theorem ohne_widerstand (θ : Tafel) (e v u : Fin 3) (h : ¬ Widerstand θ e) : rundeV1 θ e v u = runde θ v :=
  if_neg h

/-- **B4.**  Erreichbar unter V1 sind genau (0,⊥,0), (1,⊥,0), (0,⊥,2), (1,⊥,2).  [Sonde 7 B1;  Sonde 11 C2] -/
theorem erreichbarV1 (θ : Tafel) :
    ErreichbarV1 θ ↔ θ = verteilung 0 ∨ θ = gemischt ∨ θ = t02 ∨ θ = t12 := by
  constructor
  · exact fun h => (vierW_iff θ).mp (erreichbarV1_vierW h)
  · have h1 : rundeV1 (verteilung 0) 0 1 0 = gemischt := by rw [tafel_eq_iff]; decide
    have h2 : rundeV1 (verteilung 0) 1 0 2 = t12 := by rw [tafel_eq_iff]; decide
    have h3 : rundeV1 t12 0 0 2 = t02 := by rw [tafel_eq_iff]; decide
    have e1 : ErreichbarV1 gemischt :=
      h1 ▸ ErreichbarV1.schritt 0 1 0 .start (by decide) (by decide) (by decide)
    have e2 : ErreichbarV1 t12 :=
      h2 ▸ ErreichbarV1.schritt 1 0 2 .start (by decide) (by decide) (by decide)
    have e3 : ErreichbarV1 t02 :=
      h3 ▸ ErreichbarV1.schritt 0 0 2 e2 (by decide) (by decide) (by decide)
    rintro (rfl | rfl | rfl | rfl)
    · exact .start
    · exact e1
    · exact e3
    · exact e2

/-- **B4, Zusatz.**  In jeder erreichbaren Tafel ist das Ich offen und das Du mit einem Vorzug belegt;  `hinauf` ist
also in jeder B-Runde erklärt.  [Sonde 9 B2] -/
theorem erreichbarV1_ich_du (θ : Tafel) (h : ErreichbarV1 θ) :
    θ ich = none ∧ ∃ d : Fin 3, θ du = some d ∧ Mem d du := by
  obtain ⟨_, h2, h3 | h3⟩ := erreichbarV1_vierW h
  · exact ⟨h2, 0, h3, by decide⟩
  · exact ⟨h2, 2, h3, by decide⟩

theorem sprung_vierW :
    ∀ θ : Tafel, VierW θ → ∀ e u : Fin 3, Mem u du →
      rundeBoben θ e u es = rundeB θ e u es ∧ rundeBoben θ e u ich = rundeB θ e u ich ∧
        rundeBoben θ e u du = rundeB θ e u du := by
  decide

/-- **B5.**  Auf den erreichbaren Tafeln ist `rundeBoben θ e u = rundeB θ e u` (u am Du):  **der Sprung ändert die
Tafeln nicht.**  Die ehrliche Marke aus § 0 der Spec. -/
theorem sprung_aendert_tafeln_nicht (θ : Tafel) (h : ErreichbarV1 θ) (e u : Fin 3) (hu : Mem u du) :
    rundeBoben θ e u = rundeB θ e u :=
  (tafel_eq_iff _ _).mpr (sprung_vierW θ (erreichbarV1_vierW h) e u hu)

theorem du_vierW :
    ∀ θ : Tafel, VierW θ → ∀ e v u : Fin 3, Mem e es → Mem v es → Mem u du → ¬ Widerstand θ e →
      rundeV1 θ e v u du = θ du := by
  decide

/-- **B6.**  Auf den erreichbaren Tafeln ändert `rundeV1` den Du-Wert nur bei Widerstand;  und bei Widerstand kann er
wechseln (Zeuge:  von `verteilung 0` mit e = 1, u = 2).  [Sonde 7 C1] -/
theorem du_wechselt_nur_in_B :
    (∀ θ : Tafel, ErreichbarV1 θ → ∀ e v u : Fin 3, Mem e es → Mem v es → Mem u du → ¬ Widerstand θ e →
        rundeV1 θ e v u du = θ du) ∧
      rundeV1 (verteilung 0) 1 0 2 du ≠ verteilung 0 du :=
  ⟨fun θ h => du_vierW θ (erreichbarV1_vierW h), by decide⟩

/-- **B7.**  Nach einer Runde mit Widerstand steht am Es der Wert e.  [Sonde 7 C2] -/
theorem es_folgt_der_welt : ∀ (θ : Tafel) (e v u : Fin 3), Widerstand θ e → rundeV1 θ e v u es = some e := by
  decide

/-- **B8.**  Die Tafeln aus `RandtafelAblauf.r4` (`verteilung 0`, `gemischt`) sind `ErreichbarV1`;  die zwei mit
Du = 2 sind es, aber nicht `Erreichbar`.  Der Du-Wert 2 kommt nur über B in den Ablauf. -/
theorem erreichbar_ohne_widerstand :
    (∀ θ : Tafel, Erreichbar θ → ErreichbarV1 θ) ∧ ErreichbarV1 (verteilung 0) ∧ ErreichbarV1 gemischt ∧
      ErreichbarV1 t02 ∧ ErreichbarV1 t12 ∧ ¬ Erreichbar t02 ∧ ¬ Erreichbar t12 := by
  refine ⟨fun θ h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases (r4 θ).mp h with h | h
    · exact (erreichbarV1 θ).mpr (Or.inl h)
    · exact (erreichbarV1 θ).mpr (Or.inr (Or.inl h))
  · exact (erreichbarV1 _).mpr (Or.inl rfl)
  · exact (erreichbarV1 _).mpr (Or.inr (Or.inl rfl))
  · exact (erreichbarV1 _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · exact (erreichbarV1 _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  · exact fun h => absurd (r4_du_ich _ h).1 (by decide)
  · exact fun h => absurd (r4_du_ich _ h).1 (by decide)

/-! ## Teil C — Spiegelfestigkeit:  die Festpunkte der Spiegelung liegen am offenen Du

Nachtrag vom 13.12.2026, nach der Spec des Mathematikers von 16:29.  **Anlass, nicht Beleg:**  Cognition and Volition
S. 17, „Being suspended in this unresolvable duality …".  Die Sätze sind Mathematik über Tafeln.

* Dass `verteilung 0` „Erkennen" und `verteilung 2` „Wollen" heißt, ist ZUORDNUNG (Faden Rev12 Fassung 14,
  „Die Haltungen").
* Das Modell sieht beide Haltungen von außen:  `spiegel` ist eine Abbildung, die hier hingeschrieben wird.  Über
  „unauflösbar" im starken Sinn der Quelle sagen die Sätze darum nichts, ebenso nichts über Universum, Preis oder
  Bewusstsein.
* `eintritt_spiegelfest` (C6) folgt fast aus der Setzung E2 (Ich := ω e).  Der Gehalt liegt in
  `spiegelfest_gdw_eintritt` (C5) und `spiegelfest_eigentlich` (C8).

Beweisform:  die Gleichheit von Tafeln wird mit `tafel_eq_iff` auf ihre drei Werte gebracht und dann entschieden. -/

/-- **C1.**  Die Spiegelung ist eine Involution auf allen Tafeln. -/
theorem spiegel_involutiv : ∀ θ : Tafel, spiegel (spiegel θ) = θ := by
  simp only [tafel_eq_iff]; decide

/-- **C2.**  Die Spiegelung tauscht `verteilung 0` (Ich offen) und `verteilung 2` (Es offen);  die zwei sind
verschieden;  `verteilung 1` (Du offen) bleibt fest.  Die Benennung der ersten als Erkennen, der zweiten als Wollen
ist ZUORDNUNG.  Die Tauschglieder folgen schon aus `omega_verteilung`;  neu sind `≠` und die Zusammenstellung. -/
theorem haltungen_getauscht :
    (spiegel (verteilung 0) = verteilung 2 ∧ spiegel (verteilung 2) = verteilung 0 ∧
      verteilung 0 ≠ verteilung 2 ∧ spiegel (verteilung 1) = verteilung 1) ∧
    (offenIn (verteilung 0) = ich ∧ offenIn (verteilung 2) = es ∧ offenIn (verteilung 1) = du) := by
  simp only [tafel_eq_iff, ne_eq]; decide

/-- **C3.**  Bleibt eine Tafel mit genau einer offenen Kontextur unter der Spiegelung fest, so ist die offene
Kontextur das Du.  Keine Tafel mit offenem Ich oder offenem Es ist ihr eigenes Spiegelbild. -/
theorem spiegelfest_nur_am_du : ∀ (θ : Tafel) (p : Ctx), OffenGenau θ p → spiegel θ = θ → p = du := by
  simp only [tafel_eq_iff]; decide

/-- **C4.**  `eintritt` hängt nicht von der Ausgangstafel ab:  er überschreibt alle drei Kontexturen. -/
theorem eintritt_unabhaengig : ∀ (θ θ' : Tafel) (e : Fin 3), eintritt θ e = eintritt θ' e := by
  simp only [tafel_eq_iff]; decide

/-- **C5.**  Die spiegelfesten Tafeln mit genau einer offenen Kontextur sind genau die Eintrittstafeln (e, ω e, ⊥). -/
theorem spiegelfest_gdw_eintritt :
    ∀ θ : Tafel, ((∃ p, OffenGenau θ p) ∧ spiegel θ = θ) ↔ ∃ e : Fin 3, θ = eintritt θ e := by
  simp only [tafel_eq_iff]; decide

/-- **C6.**  Jede Eintrittstafel ist spiegelfest.  Folgt fast aus der Setzung E2 (Ich := ω e). -/
theorem eintritt_spiegelfest : ∀ (θ : Tafel) (e : Fin 3), spiegel (eintritt θ e) = eintritt θ e := by
  simp only [tafel_eq_iff]; decide

/-- **C7.**  Keine der vier Tafeln (Es 0 oder 1, Ich offen, Du 0 oder 2) ist spiegelfest;  ihr Spiegelbild hat das Es
offen. -/
theorem erreichbare_nicht_spiegelfest : ∀ θ : Tafel, VierW θ → spiegel θ ≠ θ ∧ offenIn (spiegel θ) = es := by
  simp only [tafel_eq_iff, ne_eq]; decide

/-- **C7, Folgerung.**  Keine unter V1 erreichbare Tafel ist spiegelfest. -/
theorem erreichbarV1_nicht_spiegelfest (θ : Tafel) (h : ErreichbarV1 θ) :
    spiegel θ ≠ θ ∧ offenIn (spiegel θ) = es :=
  erreichbare_nicht_spiegelfest θ (erreichbarV1_vierW h)

/-- **C8.**  Eigentliche spiegelfeste Tafeln mit offenem Du – jeder Wert liegt in seiner Kontextur – gibt es genau zwei:
`verteilung 1` = (1, 1, ⊥) und die Eintrittstafel zu 0, (0, 2, ⊥).  Die dritte Tafel aus C5, (2, 0, ⊥), trägt Werte
außerhalb ihrer Kontexturen. -/
theorem spiegelfest_eigentlich :
    ∀ θ : Tafel, (OffenGenau θ du ∧ spiegel θ = θ ∧ ∀ q v, θ q = some v → Mem v q) ↔
      (θ = verteilung 1 ∨ θ = eintritt θ 0) := by
  simp only [tafel_eq_iff]; decide

/-- **C9.**  Eine Stufe höher:  die Spiegelung tauscht die zwei Hebungen des Vorzugs am Du, sie sind verschieden, und
fest bleiben die Paarung und ihre beiden Glieder.  Zusammenstellung aus A4, A8, A9. -/
theorem spiegel4_tauscht_hebungen :
    spiegel4 (hinauf d0) = hinauf d2 ∧ spiegel4 (hinauf d2) = hinauf d0 ∧ hinauf d0 ≠ hinauf d2 ∧
      vergiss (spiegel4 (hinauf d0)) = vergiss (hinauf d0) ∧ smulK σ02 k02 = k02 ∧ smulK σ02 k13 = k13 := by
  decide

/-- Gegenprobe als Wache:  am offenen Du kommen Festpunkte wirklich vor. -/
example : ¬ ∀ θ : Tafel, OffenGenau θ du → spiegel θ ≠ θ := by
  simp only [tafel_eq_iff, ne_eq]; decide

/-! ## Wachen — gemessene Axiomprofile, verbatim eingefroren (Stand des Baus 09.12.2026) -/

/-- info: 'Reformulation.Proemial.RandtafelSprung.fin4_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms fin4_cases

/-- info: 'Reformulation.Proemial.RandtafelSprung.forall_kontextur4' does not depend on any axioms -/
#guard_msgs in #print axioms forall_kontextur4

/-- info: 'Reformulation.Proemial.RandtafelSprung.kontextur4_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms kontextur4_cases

/-- info: 'Reformulation.Proemial.RandtafelSprung.Disj4.symm' does not depend on any axioms -/
#guard_msgs in #print axioms Disj4.symm

/-- info: 'Reformulation.Proemial.RandtafelSprung.forall_paarung' depends on axioms: [propext] -/
#guard_msgs in #print axioms forall_paarung

/-- info: 'Reformulation.Proemial.RandtafelSprung.paarung_deckt' depends on axioms: [propext] -/
#guard_msgs in #print axioms paarung_deckt

/-- info: 'Reformulation.Proemial.RandtafelSprung.paarung_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms paarung_cases

/-- info: 'Reformulation.Proemial.RandtafelSprung.forall_vorzugDu' depends on axioms: [propext] -/
#guard_msgs in #print axioms forall_vorzugDu

/-- info: 'Reformulation.Proemial.RandtafelSprung.heb_mem_k02' depends on axioms: [propext] -/
#guard_msgs in #print axioms heb_mem_k02

/-- info: 'Reformulation.Proemial.RandtafelSprung.mem_smulK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_smulK

/-- info: 'Reformulation.Proemial.RandtafelSprung.a_eq_zero_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms a_eq_zero_of_mem

/-- info: 'Reformulation.Proemial.RandtafelSprung.disj_smulK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms disj_smulK

/-- info: 'Reformulation.Proemial.RandtafelSprung.glied_smulP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms glied_smulP

/-- info: 'Reformulation.Proemial.RandtafelSprung.invF_tupF' depends on axioms: [propext] -/
#guard_msgs in #print axioms invF_tupF

/-- info: 'Reformulation.Proemial.RandtafelSprung.tupF_invF' depends on axioms: [propext] -/
#guard_msgs in #print axioms tupF_invF

/-- info: 'Reformulation.Proemial.RandtafelSprung.gueltig_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gueltig_perm

/-- info: 'Reformulation.Proemial.RandtafelSprung.perm_eq_permVon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms perm_eq_permVon

/-- info: 'Reformulation.Proemial.RandtafelSprung.forall_perm4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forall_perm4

/-- info: 'Reformulation.Proemial.RandtafelSprung.exists_perm4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_perm4

/-- info: 'Reformulation.Proemial.RandtafelSprung.σ02_eq_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms σ02_eq_swap

/-- info: 'Reformulation.Proemial.RandtafelSprung.exists_kontextur4' does not depend on any axioms -/
#guard_msgs in #print axioms exists_kontextur4

/-- info: 'Reformulation.Proemial.RandtafelSprung.exists_paarung' depends on axioms: [propext] -/
#guard_msgs in #print axioms exists_paarung

/-- info: 'Reformulation.Proemial.RandtafelSprung.perm_eq_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms perm_eq_iff

/-- info: 'Reformulation.Proemial.RandtafelSprung.paarung_des_du_eindeutig' depends on axioms: [propext] -/
#guard_msgs in #print axioms paarung_des_du_eindeutig

/-- info: 'Reformulation.Proemial.RandtafelSprung.keine_paarung_bei_drei' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms keine_paarung_bei_drei

/-- info: 'Reformulation.Proemial.RandtafelSprung.unvermittelt_sind_paarungen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unvermittelt_sind_paarungen

/-- info: 'Reformulation.Proemial.RandtafelSprung.hinauf_injektiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms hinauf_injektiv

/-- info: 'Reformulation.Proemial.RandtafelSprung.vergiss_hinauf_konstant' depends on axioms: [propext] -/
#guard_msgs in #print axioms vergiss_hinauf_konstant

/-- info: 'Reformulation.Proemial.RandtafelSprung.stab_piDu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stab_piDu

/-- info: 'Reformulation.Proemial.RandtafelSprung.stab_hinauf_punktweise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stab_hinauf_punktweise

/-- info: 'Reformulation.Proemial.RandtafelSprung.stab_hinauf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stab_hinauf

/-- info: 'Reformulation.Proemial.RandtafelSprung.faser_ohne_auszeichnung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms faser_ohne_auszeichnung

/-- info: 'Reformulation.Proemial.RandtafelSprung.omega_eindeutig_punktweise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_eindeutig_punktweise

/-- info: 'Reformulation.Proemial.RandtafelSprung.omega_eindeutig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms omega_eindeutig

/-- info: 'Reformulation.Proemial.RandtafelSprung.omega_eindeutig_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omega_eindeutig_swap

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegel4_hinauf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegel4_hinauf

/-- info: 'Reformulation.Proemial.RandtafelSprung.hinab_hinauf' depends on axioms: [propext] -/
#guard_msgs in #print axioms hinab_hinauf

/-- info: 'Reformulation.Proemial.RandtafelSprung.zweites_glied_verloren' depends on axioms: [propext] -/
#guard_msgs in #print axioms zweites_glied_verloren

/-- info: 'Reformulation.Proemial.RandtafelSprung.akt_dann_hinab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms akt_dann_hinab

/-- info: 'Reformulation.Proemial.RandtafelSprung.keine_paarung_bei_fuenf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms keine_paarung_bei_fuenf

/-- info: 'Reformulation.Proemial.RandtafelSprung.vierW_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vierW_iff

/-- info: 'Reformulation.Proemial.RandtafelSprung.vierW_schritt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vierW_schritt

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbarV1_vierW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbarV1_vierW

/-- info: 'Reformulation.Proemial.RandtafelSprung.eintritt_tafeln' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eintritt_tafeln

/-- info: 'Reformulation.Proemial.RandtafelSprung.rundeB_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rundeB_form

/-- info: 'Reformulation.Proemial.RandtafelSprung.ohne_widerstand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ohne_widerstand

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbarV1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbarV1

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbarV1_ich_du' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbarV1_ich_du

/-- info: 'Reformulation.Proemial.RandtafelSprung.sprung_vierW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sprung_vierW

/-- info: 'Reformulation.Proemial.RandtafelSprung.sprung_aendert_tafeln_nicht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sprung_aendert_tafeln_nicht

/-- info: 'Reformulation.Proemial.RandtafelSprung.du_vierW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms du_vierW

/-- info: 'Reformulation.Proemial.RandtafelSprung.du_wechselt_nur_in_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms du_wechselt_nur_in_B

/-- info: 'Reformulation.Proemial.RandtafelSprung.es_folgt_der_welt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms es_folgt_der_welt

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbar_ohne_widerstand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbar_ohne_widerstand

/-! ### Wachen zu Teil C (gemessen am 13.12.2026, nach grünem Bau) -/

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegel_involutiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegel_involutiv

/-- info: 'Reformulation.Proemial.RandtafelSprung.haltungen_getauscht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms haltungen_getauscht

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegelfest_nur_am_du' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegelfest_nur_am_du

/-- info: 'Reformulation.Proemial.RandtafelSprung.eintritt_unabhaengig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eintritt_unabhaengig

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegelfest_gdw_eintritt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegelfest_gdw_eintritt

/-- info: 'Reformulation.Proemial.RandtafelSprung.eintritt_spiegelfest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eintritt_spiegelfest

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbare_nicht_spiegelfest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbare_nicht_spiegelfest

/-- info: 'Reformulation.Proemial.RandtafelSprung.erreichbarV1_nicht_spiegelfest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms erreichbarV1_nicht_spiegelfest

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegelfest_eigentlich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegelfest_eigentlich

/-- info: 'Reformulation.Proemial.RandtafelSprung.spiegel4_tauscht_hebungen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegel4_tauscht_hebungen

end Reformulation.Proemial.RandtafelSprung
