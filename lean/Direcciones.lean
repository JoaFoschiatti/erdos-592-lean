import Etiquetas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Mezcla de las dos vistas de un árbol de profundidad tres

En cada profundidad los nodos se numeran de izquierda a derecha. Dos
marcas pasan por el mismo nodo exactamente cuando sus números coinciden.
La relación de igualdad en un nivel implica la de los niveles anteriores.
Las direcciones, con tres etiquetas acotadas, se usan solo para relacionar
dos testigos, que pueden tener cantidades de nodos diferentes.
-/
noncomputable section
namespace Particion592.Etiquetas

abbrev Piso := Fin 3
abbrev Clave (L : ℕ) := Fin L × (Piso → Fin (4*L+1))
abbrev Resumen (L : ℕ) := Bool → Set (Clave L)

theorem finito (L : ℕ) : Finite (Resumen L) := by
  classical
  exact Finite.of_fintype _

/-- Datos extraídos de un árbol común. Las dos hojas de igual símbolo
en vistas opuestas corresponden a la misma marca doble. -/
structure Testigo (L : ℕ) (d : Duenos) where
  capa : Piso → Capa L
  n : Bool → ℕ
  simbolo : (b : Bool) → Fin (n b) → Fin L
  nodo : (b : Bool) → Fin (n b) → (k : Piso) → Fin (capa k).n
  ve_marca : ∀ b i, ve d (simbolo b i).val b
  intervalo : ∀ b i k, ((capa k).banda (nodo b i k)).incluye d (simbolo b i).val
  misma : ∀ b i j, i ≤ j → ∀ k, nodo b i k ≤ nodo b j k
  distinta : ∀ b c i j, simbolo b i < simbolo c j → ∀ k, nodo b i k ≤ nodo c j k
  ancestro : ∀ b c i j k l, k ≤ l → nodo b i l = nodo c j l → nodo b i k = nodo c j k
  hoja : ∀ b i j, nodo b i 2 = nodo b j 2 → i=j
  doble : ∀ b c i j, b≠c → (nodo b i 2 = nodo c j 2 ↔ simbolo b i = simbolo c j)

namespace Testigo

variable {L : ℕ} {d : Duenos} (u v : Testigo L d) {b c : Bool}

def tag (b : Bool) (i : Fin (u.n b)) (k : Piso) :=
  ((u.capa k).banda (u.nodo b i k)).etiqueta

def clave (b : Bool) (i : Fin (u.n b)) : Clave L :=
  (u.simbolo b i,fun k => ⟨u.tag b i k,Nat.lt_succ_of_le (cota ((u.capa k).limite _)).2⟩)

def resumen : Resumen L := fun b => Set.range (u.clave b)

theorem igual_tag (i : Fin (u.n b)) (j : Fin (u.n c)) (bc : b≠c) (k : Piso) :
    u.tag b i k = u.tag c j k ↔ u.nodo b i k = u.nodo c j k := by
  constructor
  · refine (u.capa k).iguales (d:=d) ?_ ?_ bc
    · exact ⟨_,u.intervalo b i k,u.ve_marca b i⟩
    exact ⟨_,u.intervalo c j k,u.ve_marca c j⟩
  intro h
  unfold tag
  rw [h]

theorem transportar (e : u.resumen=v.resumen) (b : Bool) (i : Fin (u.n b)) :
    ∃ j : Fin (v.n b), u.simbolo b i = v.simbolo b j ∧
      ∀ k, u.tag b i k = v.tag b j k := by
  have h : u.clave b i ∈ u.resumen b := ⟨i,rfl⟩
  rw [e] at h
  obtain ⟨j,t⟩ := h
  exact ⟨j,congrArg Prod.fst t.symm,fun k =>
    congrArg (fun r : Clave L => (r.2 k).val) t.symm⟩

abbrev Lugar := ℕ × ℕ
def orden (p q : Lugar) := p.1 < q.1 ∨ (p.1=q.1 ∧ p.2≤q.2)

/-- Las etiquetas privadas conservan el número del nodo. Una etiqueta
compartida utiliza el segundo componente cero en las dos vistas. -/
def sitio (b : Bool) (i : Fin (u.n b)) (k : Piso) : Lugar := by
  classical
  exact (u.tag b i k, if ∃ j : Fin (v.n (!b)), u.tag b i k = v.tag (!b) j k
    then 0 else (u.nodo b i k).val)

private theorem compartido (b : Bool) (i : Fin (u.n b)) (k : Piso)
    (q : ∃ j, u.tag b i k=v.tag (!b) j k) :
    u.sitio v b i k = (u.tag b i k,0) := by
  unfold sitio
  rw [ite_eq_left q]

theorem cruzados (i : Fin (u.n b)) (j : Fin (v.n c)) (h : b≠c) (k : Piso) :
    u.sitio v b i k = v.sitio u c j k ↔ u.tag b i k = v.tag c j k := by
  refine ⟨fun e => congrArg Prod.fst e,?_⟩
  intro e
  have t : (!b)=c := by cases b <;> cases c <;> simp_all
  subst c
  have a : ∃ w, u.tag b i k=v.tag (!b) w k := ⟨j,e⟩
  have r : ∃ w, v.tag (!b) j k=u.tag b w k := ⟨i,e.symm⟩
  have t : ∃ w, v.tag (!b) j k = u.tag (!(!b)) w k := by
    cases b <;> exact r
  rw [compartido u v _ _ _ a,compartido v u _ _ _ t,e]

theorem fiel (e : u.resumen=v.resumen) (b : Bool) (i j : Fin (u.n b)) (k : Piso) :
    u.sitio v b i k = u.sitio v b j k ↔ u.nodo b i k = u.nodo b j k := by
  constructor
  · intro sit
    have t : u.tag b i k = u.tag b j k := congrArg Prod.fst sit
    by_cases q : ∃ w, u.tag b i k=v.tag (!b) w k
    · obtain ⟨w,hw⟩ := q
      obtain ⟨z,_,h⟩ := v.transportar u e.symm (!b) w
      have a : b≠(!b) := by cases b <;> decide
      exact ((u.igual_tag i z a k).mp (hw.trans (h k))).trans
        ((u.igual_tag j z a k).mp (t.symm.trans (hw.trans (h k)))).symm
    · have s := congrArg Prod.snd sit
      apply Fin.ext
      simpa only [sitio,← t,ite_eq_right q] using s
  intro h
  simp only [sitio,tag,h]
  rfl

theorem etiqueta_ordenada {k : Piso} {i j : Fin (u.capa k).n} (e : i≤j) :
    ((u.capa k).banda i).etiqueta ≤ ((u.capa k).banda j).etiqueta := by
  rcases e.eq_or_lt with rfl|h
  · exact le_rfl
  exact sube ((u.capa k).separa _ _ h)

theorem interna (b : Bool) {i j : Fin (u.n b)} (h : i≤j) (k : Piso) :
    orden (u.sitio v b i k) (u.sitio v b j k) := by
  have s := u.misma b i j h k
  have l : u.tag b i k ≤ u.tag b j k := u.etiqueta_ordenada s
  rcases l.eq_or_lt with r|r
  · right
    refine ⟨r,?_⟩
    simp only [sitio,r]
    split
    · exact le_rfl
    exact s
  exact .inl r

theorem externa (e : u.resumen=v.resumen) (i : Fin (u.n b)) (j : Fin (v.n c))
    (h : b≠c) (q : u.simbolo b i ≤ v.simbolo c j) (k : Piso) :
    orden (u.sitio v b i k) (v.sitio u c j k) := by
  obtain ⟨z,t,p⟩ := v.transportar u e.symm c j
  rw [t] at q
  have l : u.nodo b i k ≤ u.nodo c z k := by
    rcases q.eq_or_lt with r|r
    · exact (u.ancestro _ _ _ _ k 2 (by change k.val ≤ 2;omega) ((u.doble b c i z h).mpr r)).le
    exact u.distinta _ _ _ _ r k
  have m : u.tag b i k ≤ v.tag c j k := by
    rw [p k];exact u.etiqueta_ordenada l
  rcases m.eq_or_lt with r|r
  · rw [(u.cruzados v i j h k).mpr r]
    exact .inr ⟨rfl,le_rfl⟩
  exact .inl r

theorem heredada (e : u.resumen=v.resumen) (i : Fin (u.n b)) (j : Fin (v.n c))
    (bc : b≠c) (k l : Piso) (kl : k≤l) (h : u.sitio v b i l=v.sitio u c j l) :
    u.sitio v b i k=v.sitio u c j k := by
  obtain ⟨z,_,p⟩ := v.transportar u e.symm c j
  have t := (u.igual_tag i z bc l).mp (((u.cruzados v i j bc l).mp h).trans (p l))
  exact (u.cruzados v i j bc k).mpr (((u.igual_tag i z bc k).mpr
    (u.ancestro _ _ _ _ k l kl t)).trans (p k).symm)

theorem coincide (e : u.resumen=v.resumen) (i : Fin (u.n b)) (j : Fin (v.n c))
    (bc : b≠c) : u.sitio v b i 2=v.sitio u c j 2 ↔ u.simbolo b i = v.simbolo c j := by
  obtain ⟨z,t,p⟩ := v.transportar u e.symm c j
  rw [cruzados _ _ _ _ bc,p 2,igual_tag _ _ _ bc,doble _ _ _ _ _ bc,t]

end Testigo
end Particion592.Etiquetas

#print axioms Particion592.Etiquetas.Testigo.fiel
#print axioms Particion592.Etiquetas.Testigo.interna
#print axioms Particion592.Etiquetas.Testigo.externa
#print axioms Particion592.Etiquetas.Testigo.heredada
#print axioms Particion592.Etiquetas.Testigo.coincide

namespace Particion592.Etiquetas
namespace Testigo
variable {L : ℕ} {d : Duenos}

structure Encaje (u v : Testigo L d) (X : Fin (u.n false) → Piso → Lugar)
    (Y : Fin (v.n true) → Piso → Lugar) : Prop where
  vista1 : ∀ i t k, X i k=X t k ↔ u.nodo false i k=u.nodo false t k
  vista2 : ∀ i t k, Y i k=Y t k ↔ v.nodo true i k=v.nodo true t k
  orden1 : ∀ i t, i≤t → ∀ k, orden (X i k) (X t k)
  orden2 : ∀ i t, i≤t → ∀ k, orden (Y i k) (Y t k)
  entre12 : ∀ i j, u.simbolo false i ≤ v.simbolo true j → ∀ k, orden (X i k) (Y j k)
  entre21 : ∀ i j, v.simbolo true j ≤ u.simbolo false i → ∀ k, orden (Y j k) (X i k)
  prefijos : ∀ i j k l, k≤l → X i l=Y j l → X i k=Y j k
  acuerdo : ∀ i j, X i 2=Y j 2 ↔ u.simbolo false i=v.simbolo true j

theorem mezclar (u v : Testigo L d) (e : u.resumen=v.resumen) :
    ∃ X Y, Encaje u v X Y :=
  ⟨u.sitio v false,v.sitio u true,u.fiel v e false,v.fiel u e.symm true,
    fun _ _ => u.interna v false,fun _ _ => v.interna u true,
    fun i j => u.externa v e i j (by decide),fun i j => v.externa u e.symm j i (by decide),
    fun i j => u.heredada v e i j (by decide),fun i j => u.coincide v e i j (by decide)⟩

end Testigo
end Particion592.Etiquetas
#print axioms Particion592.Etiquetas.Testigo.mezclar
