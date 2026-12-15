import Huecos

/-!
# Acoplamiento de una operación ordinaria completa

Los dos pedidos pueden tener longitudes diferentes. Se usa la proyección
de la tupla física con máximo común. Luego se recorren todos los hijos,
incluidos los que ninguna partida había seleccionado.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo Proceso Tuplas

variable {A I J : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ}
  {S T : Banda} {i a b : Actor} {l t : List (Rama A)} {p q : List Bool}

def padron (U : Ultrafilter ℕ) (μ : Ultrafilter A) :=
  U.bind (fun n => serie μ (n+1))

def montar (μ : Ultrafilter A) (l : List (Rama A)) (u : List ℕ) :=
  hilera (llenar μ (u.getLastD 0 + 1) 0 u.dropLast l)

theorem montar_eq (μ : Ultrafilter A) (l : List (Rama A)) (j : List ℕ) (m : ℕ) :
    montar μ l (j++[m]) = hilera (llenar μ (m+1) 0 j l) := by
  simp [montar]

def ordinaria (U : Ultrafilter ℕ) (μ : Ultrafilter A) (l : List (Rama A)) :=
  consulta (serie U (l.length+1)) (montar μ l)

theorem ordinaria_zona (U : Ultrafilter ℕ) (h : correcta μ l) :
    (ordinaria U μ l).senales (zona l) := fun _ =>
  senales_mono (hilera_senales (llenar_correcta _ _ _ h)) (llenar_zona _ _ _ _)

theorem ordinaria_transmite (U : Ultrafilter ℕ) (h : correcta μ l) :
    (ordinaria U μ l).transmite (padron U μ) := by
  intro P e
  let S := {n | ∀ᶠ x in serie μ (n+1), P x}
  have hS : S ∈ U := e
  change ∀ᶠ u in serie U (l.length+1), (montar μ l u).cumple P
  filter_upwards [maximo U hS l.length] with u hu
  obtain ⟨j,m,_,hv,rfl⟩ := hu
  rw [montar_eq]
  apply hilera_transmite (llenar_correcta _ _ _ h)
  rw [llenar_largo]
  exact hv

theorem Alinea.acoplar (h : Alinea i a b μ l t p q) (lib : U.toFilter ≤ atTop) :
    Concierto i a b (zona l) (zona t) (padron U μ) (ordinaria U μ l) (ordinaria U μ t) where
  izq := ordinaria_zona _ h.valida.1
  der := ordinaria_zona _ h.valida.2
  trans1 := ordinaria_transmite _ h.valida.1
  trans2 := ordinaria_transmite _ h.valida.2
  tocar := by
    intro V x y f g z
    apply aceptar_dos
    intro S T
    let E := {m | ∀ᶠ v in serie μ (m+1), Acopla i a b (x v) (y v)}
    have he : E ∈ U := z
    let r := fun u : Bool => if u then q else p
    let L := fun u : Bool => if u then T.val else S.val
    obtain ⟨lg,cp,cq⟩ := h.cuenta
    have len : ∀ u, (r u).length=p.length := by
      intro u;cases u
      · exact rfl
      exact lg.symm
    have grande : ∀ u, L u ∈ serie U (cupo (r u)+1) := by
      intro u
      cases u
      · change S.val ∈ serie U (cupo p+1)
        rw [cp]
        exact Ultrafilter.frequently_iff_eventually.mp S.property
      change T.val ∈ serie U (cupo q+1)
      rw [cq]
      exact Ultrafilter.frequently_iff_eventually.mp T.property
    obtain ⟨j,m,lj,hm,w,_,e⟩ := simultaneas lib p.length 0 r len L grande he
    refine ⟨_,e false,_,e true,?_⟩
    obtain ⟨asc,_,lt⟩ := List.pairwise_append.mp w
    have u := lleno (n:=m+1) (k:=0) h lj asc (fun _ _ => Nat.zero_le _) (by
      intro v hv
      have qv := lt v hv m List.mem_cons_self
      change v<m at qv
      omega)
    have q := u.en_fila.ampliar (llenar_zona _ _ _ _) (llenar_zona _ _ _ _)
    rw [llenar_largo] at q
    rw [montar_eq,montar_eq]
    exact q.tocar x y f g hm

/-- El número de hijos y sus etiquetas se deciden al abrir el nodo.
La cuantificación es sobre todas las opciones posibles en cada vista. -/
theorem ordinarias_conjuntas {L : I → List (Rama A)} {R : J → List (Rama A)}
    (lib : U.toFilter ≤ atTop)
    (dl : ∀ u, correcta μ (L u) ∧ zona (L u) ⊆ S)
    (dr : ∀ v, correcta μ (R v) ∧ zona (R v) ⊆ T)
    (h : ∀ u v, ∃ p q, Alinea i a b μ (L u) (R v) p q) :
    Concierto i a b S T (padron U μ) (elige I (fun u => ordinaria U μ (L u)))
      (elige J (fun v => ordinaria U μ (R v))) where
  izq u := senales_mono (ordinaria_zona _ (dl u).1) (dl u).2
  der v := senales_mono (ordinaria_zona _ (dr v).1) (dr v).2
  trans1 _ e u := ordinaria_transmite _ (dl u).1 _ e
  trans2 _ e v := ordinaria_transmite _ (dr v).1 _ e
  tocar := by
    intro V x y f g z
    refine .pide1 fun u => .pide2 fun v => ?_
    obtain ⟨p,q,r⟩ := h u v
    exact ((r.acoplar lib).ampliar (dl u).2 (dr v).2).tocar x y f g z

end Particion592.Interaccion
#print axioms Particion592.Interaccion.ordinarias_conjuntas
