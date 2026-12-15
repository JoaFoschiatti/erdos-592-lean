import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.List.Sort

/-!
# Paso de un nivel al siguiente en la construcción de los ultrafiltros

El parámetro X es el espacio de entradas del nivel anterior. Para cada
entrada x e hijo v, G x v es el filtro que debe extender la elección en el
prefijo que acaba de completarse. En el primer nivel es el filtro de conos
con umbral. En los demás es la preimagen del ultrafiltro anterior.

La prueba no supone que las entradas ni los ultrafiltros sean numerables.
-/

noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592

universe u v
variable {X : Type u} {B : Type v}

private abbrev Carga (X : Type u) := Ordinal.{0} × Set X
private def antes (a b : Carga X) : Prop := b.1 ≤ a.1
private def ordenada (L : List (Carga X)) : Prop := L.Pairwise antes

private theorem ordenar (L : List (Carga X)) :
    ∃ M : List (Carga X), ordenada M ∧ ∀ a, a ∈ M ↔ a ∈ L := by
  classical
  let : Std.Total (antes (X := X)) := ⟨fun a b => le_total b.1 a.1⟩
  let : IsTrans (Carga X) antes := ⟨fun _ _ _ h g => le_trans g h⟩
  refine ⟨_, List.pairwise_mergeSort' antes L, ?_⟩
  intro a
  exact (List.mergeSort_perm L _).mem_iff

private def peso : List (Carga X) → Ordinal.{0}
  | [] => 0
  | x :: l => ω ^ x.1 + peso l

private theorem peso_menor {c : Ordinal.{0}} {L : List (Carga X)}
    (h : ∀ z ∈ L, z.1 < c) : peso L < ω ^ c := by
  induction L with
  | nil => exact opow_pos _ omega0_pos
  | cons x l ih =>
    apply isPrincipal_add_omega0_opow c
    · exact (opow_lt_opow_iff_right one_lt_omega0).2 (h x List.mem_cons_self)
    · exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

private theorem quitarCabeza (x : Carga X) (L R : List (Carga X))
    (hl : ordenada (x :: L)) (hr : ∀ z ∈ R, z.1 < x.1) :
    ∃ M : List (Carga X), ordenada M ∧ peso M < peso (x :: L) ∧
      ∀ z, z ∈ M ↔ z ∈ L ∨ z ∈ R := by
  induction L with
  | nil =>
    obtain ⟨M, ho, hm⟩ := ordenar R
    refine ⟨M, ho, ?_, ?_⟩
    · simp only [peso, add_zero]
      exact peso_menor fun z hz => hr z ((hm z).1 hz)
    · simpa using hm
  | cons y l ih =>
    obtain ⟨hxl, hyl⟩ := List.pairwise_cons.mp hl
    have hyx : y.1 ≤ x.1 := hxl y List.mem_cons_self
    rcases hyx.eq_or_lt with heq | hlt
    · obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hyl
      have hxl' : ordenada (x :: l) :=
        List.pairwise_cons.mpr ⟨fun z hz => hxl z (List.mem_cons_of_mem _ hz), ht⟩
      obtain ⟨M, ho, hw, hm⟩ := ih hxl'
      refine ⟨y :: M, List.pairwise_cons.mpr ⟨?_, ho⟩, ?_, ?_⟩
      · intro z hz
        rcases (hm z).1 hz with hz' | hz'
        · exact hy z hz'
        · exact (hr z hz').le.trans heq.ge
      · simp only [peso, heq] at hw ⊢
        exact (add_lt_add_iff_left _).2 hw
      · intro z
        simp only [List.mem_cons, hm, or_assoc]
    · obtain ⟨M, ho, hm⟩ := ordenar ((y :: l) ++ R)
      refine ⟨M, ho, ?_, ?_⟩
      · have hh : peso M < ω ^ x.1 := by
          apply peso_menor
          intro z hz
          rcases List.mem_append.mp ((hm z).1 hz) with hz' | hz'
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · exact hlt
            · exact lt_of_le_of_lt ((List.pairwise_cons.mp hyl).1 z hz'') hlt
          · exact hr z hz'
        exact hh.trans_le le_self_add
      · simpa only [List.mem_append] using hm

private theorem reemplazar {x : Carga X} {L R : List (Carga X)}
    (hl : ordenada L) (hx : x ∈ L) (hr : ∀ z ∈ R, z.1 < x.1) :
    ∃ M : List (Carga X), ordenada M ∧ peso M < peso L ∧
    (∀ z ∈ M, z ∈ L ∨ z ∈ R) ∧ (∀ z ∈ L, z ≠ x → z ∈ M) ∧ (∀ z ∈ R, z ∈ M) := by
  induction L with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      obtain ⟨M, ho, hw, hm⟩ := quitarCabeza x l R hl hr
      refine ⟨M, ho, hw, ?_, ?_, fun z hz => (hm z).2 (.inr hz)⟩
      · intro z hz
        exact ((hm z).1 hz).imp_left (List.mem_cons_of_mem _)
      · intro z hz hne
        exact (hm z).2 (.inl ((List.mem_cons.mp hz).resolve_left hne))
    · obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hl
      obtain ⟨M, ho, hw, hs, hm, hk⟩ := ih ht h
      refine ⟨y :: M, List.pairwise_cons.mpr ⟨?_, ho⟩, (add_lt_add_iff_left _).2 hw,
        ?_, ?_, fun z hz => List.mem_cons_of_mem _ (hk z hz)⟩
      · intro z hz
        rcases hs z hz with hz' | hz'
        · exact hy z hz'
        · exact (hr z hz').le.trans (hy x h)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact .inl List.mem_cons_self
        · exact (hs z hz').imp_left (List.mem_cons_of_mem _)
      · intro z hz ne
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hm z hz' ne)

variable (E : Filter B) (G : X → B → Filter X)

/-- Una entrada del próximo nivel se especifica aquí por su proyección x
y la existencia de ultrafiltros admisibles para casi todos sus hijos.
No se necesita fijar representantes de las clases de funciones. -/
def Cap (r : Ordinal.{0}) (U : Ultrafilter X) : Prop :=
  ∀ s, s < r → ∀ A ∈ U, ∃ x ∈ A, ∀ᶠ v in E,
    ∃ V : Ultrafilter X, V.toFilter ≤ G x v ∧ A ∈ V ∧ Cap s V
termination_by r

private def mala (z : Carga X) : Prop :=
  ¬∃ x ∈ z.2, ∀ᶠ v in E, ∃ V : Ultrafilter X,
    V.toFilter ≤ G x v ∧ z.2 ∈ V ∧ Cap E G z.1 V

private def cubre (L : List (Carga X)) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ z ∈ L, x ∈ z.2

private def pequeno (r : Ordinal.{0}) (A : Set X) : Prop :=
  ∃ L : List (Carga X), (∀ z ∈ L, z.1 < r ∧ mala E G z) ∧ cubre L A

private theorem alternativa (r : Ordinal.{0}) (P : Filter X) (A : Set X) :
    (∃ U : Ultrafilter X, U.toFilter ≤ P ∧ A ∈ U ∧ Cap E G r U) ∨
      ∃ S ∈ P, pequeno E G r (A ∩ S) := by
  classical
  by_cases h : ∃ S ∈ P, pequeno E G r (A ∩ S)
  · exact .inr h
  left
  let F : Filter X := {
    sets := {T | ∃ S ∈ P, pequeno E G r ((A ∩ S) \ T)}
    univ_sets := by
      exact ⟨univ, univ_mem, [], by simp, fun x hx => (hx.2 trivial).elim⟩
    sets_of_superset := by
      rintro Y Z ⟨S, hS, l, hm, hc⟩ sub
      exact ⟨S, hS, l, hm, fun x hx => hc x ⟨hx.1, fun hy => hx.2 (sub hy)⟩⟩
    inter_sets := by
      rintro Y Z ⟨S, hS, l, hm, hc⟩ ⟨T, hT, j, hj, hd⟩
      refine ⟨S ∩ T, inter_mem hS hT, l ++ j, ?_, ?_⟩
      · intro z hz
        exact (List.mem_append.mp hz).elim (hm z) (hj z)
      · rintro x ⟨⟨ha, hs, ht⟩, hn⟩
        by_cases hy : x ∈ Y
        · obtain ⟨z, hz, h'⟩ := hd x ⟨⟨ha, ht⟩, fun hZ => hn ⟨hy,hZ⟩⟩
          exact ⟨z, List.mem_append.mpr (.inr hz), h'⟩
        · obtain ⟨z, hz, h'⟩ := hc x ⟨⟨ha,hs⟩, hy⟩
          exact ⟨z, List.mem_append.mpr (.inl hz), h'⟩
  }
  have proper : F.NeBot := by
    constructor
    intro heq
    have he : (∅ : Set X) ∈ F := heq.symm ▸ mem_bot
    obtain ⟨S, hs, l, hm, hc⟩ := he
    exact h ⟨S, hs, l, hm, fun x hx => hc x ⟨hx, id⟩⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le F
  refine ⟨U, ?_, ?_, ?_⟩
  · intro S hS
    apply hU
    exact ⟨S, hS, [], by simp, fun x hx => (hx.2 hx.1.2).elim⟩
  · apply hU
    exact ⟨univ, univ_mem, [], by simp, fun x hx => (hx.2 hx.1.1).elim⟩
  · rw [Cap]
    intro s hs D hD
    by_contra hn
    have hb : mala E G (s,D) := hn
    have hDc : Dᶜ ∈ U := by
      apply hU
      refine ⟨univ, univ_mem, [(s,D)], ?_, ?_⟩
      · intro z hz
        rw [List.mem_singleton] at hz
        subst z
        exact ⟨hs,hb⟩
      · intro x hx
        exact ⟨(s,D), List.mem_cons_self, by simpa using hx.2⟩
    exact (Ultrafilter.compl_mem_iff_notMem.mp hDc) hD

/-- Si el nivel previo permite continuar eligiendo un hijo genérico y
una nueva entrada de cualquier reserva menor, se puede subir un nivel
a cambio de la exponenciación ordinal de base ω. -/
theorem subirNivel
    (P : X → Ordinal.{0} → Prop)
    (paso : ∀ x r, P x r → ∀ᶠ v in E, ∀ S ∈ G x v, ∀ t, t < r →
      ∃ y ∈ S, P y t ∧ ∀ᶠ w in E, S ∈ G y w)
    (inicio : Filter X) (r : Ordinal.{0})
    (grande : ∀ S ∈ inicio, ∀ t, t < ω ^ r →
      ∃ x ∈ S, P x t ∧ ∀ᶠ v in E, S ∈ G x v) :
    ∃ U : Ultrafilter X, U.toFilter ≤ inicio ∧ Cap E G r U := by
  classical
  rcases alternativa E G r inicio univ with ⟨U, hu, _, hc⟩ | ⟨S, hs, L, hb, ht⟩
  · exact ⟨U, hu, hc⟩
  rw [univ_inter] at ht
  obtain ⟨M, hm, he⟩ := ordenar L
  obtain ⟨x, hx, hp, hq⟩ := grande S hs (peso M)
    (peso_menor fun z hz => (hb z ((he z).mp hz)).1)
  exfalso
  suffices bad : ∀ c : Ordinal.{0}, ∀ N : List (Carga X), peso N = c →
      ordenada N → (∀ z ∈ N, mala E G z) → ∀ A : Set X, cubre N A →
      ∀ x ∈ A, P x c → (∀ᶠ v in E, A ∈ G x v) → False by
    exact bad _ M rfl hm (fun z hz => (hb z ((he z).mp hz)).2) S
      (fun y hy => by
        obtain ⟨z, h, g⟩ := ht y hy
        exact ⟨z, (he z).mpr h, g⟩) x hx hp hq
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro N hn ho hbad A cov u hu pu qu
    obtain ⟨z, hz, hzu⟩ := cov u hu
    apply hbad z hz
    refine ⟨u, hzu, ?_⟩
    filter_upwards [paso u c pu, qu] with v step ha
    rcases alternativa E G z.1 (G u v) z.2 with ok | ⟨S', hs', R, hr, hc⟩
    · exact ok
    obtain ⟨T, ot, wt, hst, hnt, hrt⟩ := reemplazar ho hz (fun b h => (hr b h).1)
    rw [hn] at wt
    obtain ⟨y, hy, py, qy⟩ := step (A ∩ S') (inter_mem ha hs') (peso T) wt
    refine (ih (peso T) wt T rfl ot ?_ (A ∩ S') ?_ y hy py qy).elim
    · intro b h
      exact (hst b h).elim (hbad b) (fun h' => (hr b h').2)
    · intro a h
      obtain ⟨b, hb', ha'⟩ := cov a h.1
      by_cases eq : b = z
      · subst b
        obtain ⟨f, hf, u'⟩ := hc a ⟨ha', h.2⟩
        exact ⟨f, hrt f hf, u'⟩
      · exact ⟨b, hnt b hb' eq, ha'⟩


/-! La construcción se puede iterar. La información sobre un prefijo
está en su filtro de prolongaciones. Para una entrada física q, base q v
es el filtro de los prefijos que se podrán elegir después del hijo v. -/

section Iteracion

variable {Q B : Type u}

structure Arbol (Q B : Type u) where
  altura : Q → Ordinal.{0}
  base : Q → B → Filter Q
  siguiente : ∀ q v D, D ∈ base q v → ∀ s, s < altura q →
    ∃ q' ∈ D, s ≤ altura q' ∧ ∀ w, D ∈ base q' w

/-- Coste ordinal de n niveles para la capacidad solicitada. -/
def coste : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0, r => r
  | n + 1, r => coste n (ω ^ r)

theorem coste_mono (n : ℕ) : StrictMono (coste n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro a b h
    exact ih ((opow_lt_opow_iff_right one_lt_omega0).mpr h)

theorem coste_fijo {e : Ordinal.{0}} (he : ω ^ e = e) (n : ℕ) : coste n e = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coste, he, ih]

/-- Un nivel incluye sus proyecciones a entradas físicas y el filtro local
que se tendrá que extender en el siguiente paso. -/
structure Nivel (T : Arbol Q B) (μ : Ultrafilter B) (n : ℕ) where
  X : Type u
  pos : X → Q
  prior : X → B → Filter X
  tiene : X → Ordinal.{0} → Prop
  abundancia : ∀ q r, coste n r ≤ T.altura q → ∃ x, pos x = q ∧ tiene x r
  cono : ∀ x, ∀ᶠ v in μ, prior x v ≤ Filter.comap pos (T.base (pos x) v)
  encajar : ∀ q (U : B → Ultrafilter X),
    (∀ᶠ v in μ, (U v).toFilter ≤ Filter.comap pos (T.base q v)) →
      ∃ x, pos x = q ∧ ∀ᶠ v in μ, (U v).toFilter ≤ prior x v
  bajar : ∀ x r, tiene x r → ∀ᶠ v in μ, ∀ S ∈ prior x v, ∀ t, t < r →
    ∃ y ∈ S, tiene y t ∧ ∀ᶠ w in μ, S ∈ prior y w

def nivelCero (T : Arbol Q B) (μ : Ultrafilter B) : Nivel T μ 0 where
  X := Q
  pos := id
  prior := T.base
  tiene := fun q r => r ≤ T.altura q
  abundancia q r h := ⟨q,rfl,h⟩
  cono q := Eventually.of_forall fun _ => le_of_eq comap_id.symm
  encajar q U h := ⟨q,rfl,by simpa only [comap_id] using h⟩
  bajar q _ hr := by
    refine Eventually.of_forall fun v S hs t ht => ?_
    obtain ⟨q', hq', h, f⟩ := T.siguiente q v S hs t (ht.trans_le hr)
    exact ⟨q',hq',h,Eventually.of_forall f⟩

namespace Nivel

variable {T : Arbol Q B} {μ : Ultrafilter B} {n : ℕ} (N : Nivel T μ n)

/-- Un punto del siguiente nivel lleva explícitamente su proyección.
Fuera de un conjunto grande de hijos, las funciones pueden tener valores arbitrarios. -/
structure Entrada where
  proj : N.X
  luego : B → Ultrafilter N.X
  compatible : ∀ᶠ v in μ, (luego v).toFilter ≤ N.prior proj v

def priorSig (y : N.Entrada) (v : B) : Filter N.Entrada :=
  Filter.comap Entrada.proj (y.luego v).toFilter

def fuerza (y : N.Entrada) (r : Ordinal.{0}) : Prop :=
  ∀ᶠ v in μ, Cap μ.toFilter N.prior r (y.luego v)

/-- Hipótesis sobre un prefijo completo del árbol sin decorar. -/
def Ofrece (T : Arbol Q B) (H : Filter Q) (r : Ordinal.{0}) : Prop :=
  ∀ D ∈ H, ∀ t, t < r → ∃ q ∈ D, t ≤ T.altura q ∧ ∀ w, D ∈ T.base q w

theorem estado (H : Filter Q) (r : Ordinal.{0})
    (h : Ofrece T H (coste (n + 1) r)) :
    ∃ U : Ultrafilter N.X, U.toFilter ≤ Filter.comap N.pos H ∧
      Cap μ.toFilter N.prior r U := by
  apply subirNivel μ.toFilter N.prior N.tiene N.bajar
  intro D hd t ht
  obtain ⟨A, ha, inc⟩ := mem_comap.mp hd
  obtain ⟨q, hq, h', preserve⟩ := h A ha (coste n t) (coste_mono n ht)
  obtain ⟨x, hx, hcap⟩ := N.abundancia q t h'
  refine ⟨x, inc (by simpa using hx.symm ▸ hq), hcap, ?_⟩
  filter_upwards [N.cono x] with v hv
  exact hv (mem_of_superset (preimage_mem_comap (hx.symm ▸ preserve v)) inc)

theorem abundanciaSig (q : Q) (r : Ordinal.{0}) (h : coste (n+1) r ≤ T.altura q) :
    ∃ y : N.Entrada, N.pos y.proj = q ∧ N.fuerza y r := by
  have existsU : ∀ v, ∃ U : Ultrafilter N.X,
      U.toFilter ≤ Filter.comap N.pos (T.base q v) ∧ Cap μ.toFilter N.prior r U := by
    intro v
    apply N.estado
    exact fun D hD t ht => T.siguiente q v D hD t (ht.trans_le h)
  choose U hU using existsU
  obtain ⟨x,hx,he⟩ := N.encajar q U (Eventually.of_forall fun v => (hU v).1)
  exact ⟨⟨x,U,he⟩,hx,Eventually.of_forall fun v => (hU v).2⟩

theorem bajarSig (x : N.Entrada) (r : Ordinal.{0}) (h : N.fuerza x r) :
    ∀ᶠ v in μ, ∀ D ∈ N.priorSig x v, ∀ s, s < r →
      ∃ y ∈ D, N.fuerza y s ∧ ∀ᶠ w in μ, D ∈ N.priorSig y w := by
  filter_upwards [h] with v hv
  intro D hD s hs
  obtain ⟨A,hA,inc⟩ := mem_comap.mp hD
  rw [Cap] at hv
  obtain ⟨z,hz,hW⟩ := hv s hs A hA
  classical
  let M (b : B) (V : Ultrafilter N.X) :=
    V.toFilter ≤ N.prior z b ∧ A ∈ V ∧ Cap μ.toFilter N.prior s V
  let U (b : B) : Ultrafilter N.X :=
    if he : ∃ V, M b V then Classical.choose he else pure z
  have hU : ∀ᶠ b in μ, M b (U b) := by
    filter_upwards [hW] with b hb
    change ∃ V, M b V at hb
    simp only [U, dite_eq_left hb]
    exact Classical.choose_spec hb
  let y : N.Entrada := ⟨z,U,hU.mono fun _ hw => hw.1⟩
  refine ⟨y,inc hz,hU.mono fun _ hw => hw.2.2,?_⟩
  filter_upwards [hU] with w hw
  exact mem_of_superset (preimage_mem_comap hw.2.1) inc

def subir : Nivel T μ (n+1) where
  X := N.Entrada
  pos := N.pos ∘ Entrada.proj
  prior := N.priorSig
  tiene := N.fuerza
  abundancia := N.abundanciaSig
  cono y := by
    filter_upwards [y.compatible, N.cono y.proj] with v h g
    exact (comap_mono (h.trans g)).trans (le_of_eq comap_comap)
  encajar q U hu := by
    let W : B → Ultrafilter N.X := fun v => (U v).map Entrada.proj
    have hw : ∀ᶠ v in μ, (W v).toFilter ≤ Filter.comap N.pos (T.base q v) := by
      filter_upwards [hu] with v h
      unfold W
      rw [Ultrafilter.coe_map, map_le_iff_le_comap, comap_comap]
      exact h
    obtain ⟨x,hx,comp⟩ := N.encajar q W hw
    exact ⟨⟨x,W,comp⟩,hx,Eventually.of_forall fun _ =>
      map_le_iff_le_comap.mp le_rfl⟩
  bajar := N.bajarSig

end Nivel

def torre (T : Arbol Q B) (μ : Ultrafilter B) : (n : ℕ) → Nivel T μ n
  | 0 => nivelCero T μ
  | n + 1 => (torre T μ n).subir

theorem estadoEpsilon (T : Arbol Q B) (μ : Ultrafilter B) {e : Ordinal.{0}}
    (he : ω ^ e = e) (H : Filter Q) (h : Nivel.Ofrece T H e) (n : ℕ) :
    ∃ U : Ultrafilter (torre T μ n).X,
      U.toFilter ≤ Filter.comap (torre T μ n).pos H ∧
      Cap μ.toFilter (torre T μ n).prior e U :=
  (torre T μ n).estado H e (by rwa [coste_fijo he])

end Iteracion


section Coherencia
variable {Q B : Type u} {T : Arbol Q B} {μ : Ultrafilter B} {n : ℕ}
namespace Nivel
variable (N : Nivel T μ n)

/-- Media de los ultrafiltros asociados a los hijos de una entrada. -/
def media (y : N.Entrada) : Ultrafilter N.X := μ.bind y.luego

theorem media_iff (y : N.Entrada) (A : Set N.X) :
    A ∈ N.media y ↔ ∀ᶠ v in μ, A ∈ y.luego v := Iff.rfl

/-- Forma de la condición de capacidad con una entrada explícita de grado superior. -/
theorem cap_iff (U : Ultrafilter N.X) (r : Ordinal.{0}) :
    Cap μ.toFilter N.prior r U ↔ ∀ s, s < r → ∀ A ∈ U,
      ∃ y : N.Entrada, y.proj ∈ A ∧ N.fuerza y s ∧ A ∈ N.media y := by
  rw [Cap]
  constructor
  · intro h s hs A ha
    obtain ⟨z,hz,hW⟩ := h s hs A ha
    classical
    let M (b : B) (V : Ultrafilter N.X) :=
      V.toFilter ≤ N.prior z b ∧ A ∈ V ∧ Cap μ.toFilter N.prior s V
    let L (b : B) : Ultrafilter N.X :=
      if he : ∃ V, M b V then Classical.choose he else pure z
    have hL : ∀ᶠ b in μ, M b (L b) := by
      filter_upwards [hW] with b hb
      change ∃ V, M b V at hb
      simp only [L, dite_eq_left hb]
      exact Classical.choose_spec hb
    let y : N.Entrada := ⟨z,L,hL.mono fun _ hw => hw.1⟩
    exact ⟨y,hz,hL.mono fun _ hw => hw.2.2,hL.mono fun _ hw => hw.2.1⟩
  · intro h s hs A ha
    obtain ⟨y,hp,hf,hm⟩ := h s hs A ha
    refine ⟨y.proj,hp,?_⟩
    filter_upwards [hf, y.compatible, (N.media_iff y A).mp hm] with v hv hcmp hA
    exact ⟨y.luego v, hcmp, hA, hv⟩

/-- La proyección de un estado de capacidad r sigue teniendo capacidad r. -/
theorem proyectar (r : Ordinal.{0}) (U : Ultrafilter N.Entrada)
    (h : Cap μ.toFilter N.priorSig r U) :
    Cap μ.toFilter N.prior r (U.map Entrada.proj) := by
  induction r using WellFoundedLT.induction generalizing U with
  | ind r ih =>
    rw [Cap] at h ⊢
    intro s hs A ha
    obtain ⟨z,hz,hW⟩ := h s hs (Entrada.proj ⁻¹' A) ha
    refine ⟨z.proj, hz, ?_⟩
    filter_upwards [hW, z.compatible] with v hv hc
    obtain ⟨V, hv, hA, hcap⟩ := hv
    exact ⟨V.map Entrada.proj, (map_le_iff_le_comap.mpr hv).trans hc,
      hA, ih s hs V hcap⟩

/-- Casi todas las entradas tienen cada capacidad menor que la del estado. -/
theorem capacidad_casi_siempre {r s : Ordinal.{0}} (U : Ultrafilter N.Entrada)
    (h : Cap μ.toFilter N.priorSig r U) (hs : s < r) :
    ∀ᶠ y in U, N.fuerza y s := by
  rw [Cap] at h
  by_contra hn
  have hm : {y | ¬ N.fuerza y s} ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hn
  obtain ⟨y,hy,hw⟩ := h s hs _ hm
  apply hy
  filter_upwards [hw] with v hv
  obtain ⟨V,hV,_,hcap⟩ := hv
  have eq : V.map Entrada.proj = y.luego v :=
    Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr hV)
  rw [← eq]
  exact N.proyectar s V hcap

/-- La media después de elegir una entrada coincide con la proyección directa. -/
theorem coherencia {r : Ordinal.{0}} (U : Ultrafilter N.Entrada)
    (hr : 0 < r) (h : Cap μ.toFilter N.priorSig r U) :
    U.bind N.media = U.map Entrada.proj := by
  apply Ultrafilter.eq_of_le
  intro A ha
  by_contra hn
  have hno : {y | A ∉ N.media y} ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr hn
  have hA : Entrada.proj ⁻¹' A ∈ U.toFilter := ha
  rw [Cap] at h
  obtain ⟨y,hy,hw⟩ := h 0 hr _ (inter_mem hA hno)
  apply hy.2
  rw [media_iff]
  filter_upwards [hw] with v hv
  obtain ⟨V,hV,hD,_⟩ := hv
  have eq : V.map Entrada.proj = y.luego v :=
    Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr hV)
  rw [← eq, Ultrafilter.mem_map]
  exact mem_of_superset hD inter_subset_left

/-- Si el Arquitecto puede contestar dentro de cada condición grande,
existe un ultrafiltro de respuestas ordinarias que preserva ambas proyecciones. -/
theorem ordinaria (U : Ultrafilter N.X) (permitidas : Set N.Entrada)
    (h : ∀ A ∈ U, ∃ y ∈ permitidas, y.proj ∈ A ∧ A ∈ N.media y) :
    ∃ J : Ultrafilter N.Entrada, permitidas ∈ J ∧
      J.map Entrada.proj = U ∧ J.bind N.media = U := by
  let F : Filter N.Entrada := {
    sets := {S | ∃ A ∈ U, ∀ y ∈ permitidas, y.proj ∈ A → A ∈ N.media y → y ∈ S}
    univ_sets := ⟨univ, univ_mem, fun _ _ _ _ => trivial⟩
    sets_of_superset := by
      rintro S T ⟨A,ha,hA⟩ hx
      exact ⟨A,ha,fun y hy hp hm => hx (hA y hy hp hm)⟩
    inter_sets := by
      rintro S T ⟨A,ha,hA⟩ ⟨D,hd,hD⟩
      exact ⟨A ∩ D, inter_mem ha hd, fun y hy hp hm =>
        ⟨hA y hy hp.1 (mem_of_superset hm inter_subset_left),
         hD y hy hp.2 (mem_of_superset hm inter_subset_right)⟩⟩
  }
  have : F.NeBot := by
    constructor
    intro he
    have hv : (∅ : Set N.Entrada) ∈ F := he.symm ▸ mem_bot
    obtain ⟨A,ha,hA⟩ := hv
    obtain ⟨y,hy,hp,hm⟩ := h A ha
    exact hA y hy hp hm
  obtain ⟨J,hJ⟩ := Ultrafilter.exists_le F
  refine ⟨J,hJ ⟨univ, univ_mem, fun y hy _ _ => hy⟩, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    intro A ha
    exact hJ ⟨A,ha,fun _ _ h _ => h⟩
  · apply Ultrafilter.eq_of_le
    intro A ha
    exact hJ ⟨A,ha,fun _ _ _ h => h⟩

end Nivel
end Coherencia


section Listas

variable {B : Type u}

/-- El residuo tras leer un prefijo completo. -/
def residuo (f : Ordinal.{0} → ℕ → Ordinal.{0}) (e : Ordinal.{0})
    (p : List (ℕ × B)) : Ordinal.{0} := p.foldl (fun r t => f r t.1) e

theorem residuo_paso (f : Ordinal.{0} → ℕ → Ordinal.{0}) (e : Ordinal.{0})
    (p : List (ℕ × B)) (n : ℕ) (v : B) :
    residuo f e (p ++ [(n,v)]) = f (residuo f e p) n := by
  simp only [residuo, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Entrada anterior a un hijo, con su cabecera ya escrita. -/
def Sitio (B : Type u) (f : Ordinal.{0} → ℕ → Ordinal.{0}) (e : Ordinal.{0}) :=
  {q : List (ℕ × B) × ℕ // 0 < residuo f e q.1}

variable {f : Ordinal.{0} → ℕ → Ordinal.{0}} {e : Ordinal.{0}}

def cerca (f : Ordinal.{0} → ℕ → Ordinal.{0}) (e : Ordinal.{0}) (p : List (ℕ × B))
    (k : ℕ) : Set (Sitio B f e) :=
  {q | (q.val.1 = p ∧ k < q.val.2) ∨
    ∃ (n : ℕ) (v : B) (s : List (ℕ × B)), k < n ∧ q.val.1 = p ++ [(n,v)] ++ s}

theorem cerca_mono {p : List (ℕ × B)} {i j : ℕ} (h : i ≤ j) :
    cerca f e p j ⊆ cerca f e p i := by
  rintro q (⟨a,b⟩ | ⟨n,v,s,k,b⟩)
  · exact Or.inl ⟨a,lt_of_le_of_lt h b⟩
  · exact Or.inr ⟨n,v,s,lt_of_le_of_lt h k,b⟩

def cono (f : Ordinal.{0} → ℕ → Ordinal.{0}) (e : Ordinal.{0}) (p : List (ℕ × B)) :
    Filter (Sitio B f e) where
  sets := {S | ∃ k, cerca f e p k ⊆ S}
  univ_sets := ⟨0,subset_univ _⟩
  sets_of_superset := by
    rintro A D ⟨k,h⟩ s
    exact ⟨k,h.trans s⟩
  inter_sets := by
    rintro A D ⟨k,h⟩ ⟨l,g⟩
    exact ⟨max k l, subset_inter ((cerca_mono (le_max_left _ _)).trans h)
      ((cerca_mono (le_max_right _ _)).trans g)⟩

def Cofinal (f : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ r k t, t < r → ∃ n, k < n ∧ t ≤ f r n

def alturaEntrada (q : Sitio B f e) := f (residuo f e q.val.1) q.val.2

def agregar (q : Sitio B f e) (v : B) := q.val.1 ++ [(q.val.2,v)]

theorem elegir (hf : Cofinal f) (p : List (ℕ × B)) (S : Set (Sitio B f e))
    (h : S ∈ cono f e p) (t : Ordinal.{0}) (ht : t < residuo f e p) :
    ∃ q ∈ S, t ≤ alturaEntrada q ∧ ∀ v, S ∈ cono f e (agregar q v) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨n,hn,hs⟩ := hf _ k _ ht
  let q : Sitio B f e := ⟨(p,n),lt_of_le_of_lt (zero_le : (0 : Ordinal) ≤ t) ht⟩
  refine ⟨q,hk (.inl ⟨rfl,hn⟩),hs,?_⟩
  intro v
  refine ⟨0, fun x hx => hk (.inr ⟨n,v,?_,hn,?_⟩)⟩
  · exact x.val.1.drop (p.length+1)
  · rcases hx with hx | ⟨m,u,s,_,hx⟩
    · simp [hx.1, agregar, q]
    · simp [hx, agregar, q]

def arbolListas (e : Ordinal.{0}) (hf : Cofinal f) :
    Arbol (Sitio B f e) B where
  altura := alturaEntrada
  base q v := cono f e (agregar q v)
  siguiente q v D h s hs := elegir hf _ _ h _ (by
    rw [agregar, residuo_paso]
    exact hs)

/-- En un residuo fijo por la exponenciación de base ω se obtiene toda
la capacidad inicial para cualquier número finito de niveles. -/
theorem torreDeListas (he : ω ^ e = e) (hf : Cofinal f) (μ : Ultrafilter B) (n : ℕ) :
    let N := torre (arbolListas e hf) μ n
    ∃ U : Ultrafilter N.X, U.toFilter ≤ Filter.comap N.pos (cono f e []) ∧
      Cap μ.toFilter N.prior e U := by
  apply estadoEpsilon _ _ he
  exact fun D h t ht => elegir hf [] D h t ht

end Listas

end Particion592

#print axioms Particion592.estadoEpsilon
#print axioms Particion592.Nivel.cap_iff
#print axioms Particion592.Nivel.proyectar
#print axioms Particion592.Nivel.capacidad_casi_siempre
#print axioms Particion592.Nivel.coherencia
#print axioms Particion592.Nivel.ordinaria

#print axioms Particion592.torreDeListas
