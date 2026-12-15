import Vueltas

/-!
# Las tres proyecciones de los montajes exterior e interior
-/
namespace Particion592.Interaccion.Espina
open Reflejo Prefijos

abbrev rep (n : ℕ) (s : Senal) := List.replicate n s

theorem pasarIzq (x y : Lista) (n : Nat) (s : Senal)
    (e : ∀ t ∈ y, s.tiempo<t.tiempo) :
    juntos (rep n s ++ x) y=List.replicate n s.evento ++ juntos x y := by
  have t := unir1 (List.replicate n s.evento) x y e
  simpa only [rep,notar,List.map_replicate] using t

theorem pasarDer (x y : Lista) (n : Nat) (s : Senal)
    (e : ∀ t ∈ x, s.tiempo<t.tiempo) :
    juntos x (rep n s ++ y)=List.replicate n s.evento ++ juntos x y := by
  have t := unir2 (List.replicate n s.evento) x y e
  simpa only [rep,notar,List.map_replicate] using t

theorem ver_unir (i : Actor) (p t : Historia) : ver i (p++t) = ver i p ++ ver i t :=
  List.filter_append _ _

theorem ver_cons (i : Actor) (e : Evento) (t : Historia) :
    ver i (e::t) = if e.actor=i then e::ver i t else ver i t := by
  simp [ver,List.filter_cons]

theorem ver_nil (i : Actor) : ver i []=[] := rfl

theorem ultima (s : Senal) : juntos [s] [s]=[s.evento] := by simp [juntos,mezclar]

def aB (r j w : ℕ) :=
  rep (r+1) (P 0 1 0) ++ rep j (P 0 1 4) ++ D 0 5 :: rep w (P 0 1 8)
def aC (m : ℕ) := rep (m+1) (P 0 2 2) ++ [D 0 5]
def bA (r j w : ℕ) :=
  rep r (P 1 0 0) ++ D 1 1 :: (rep j (P 1 0 4) ++ rep w (P 1 0 8))
def bC (k : ℕ) := D 1 1 :: rep (k+1) (P 1 2 6)
def cA (m : ℕ) := rep m (P 2 0 2) ++ [D 2 3]
def cB (k : ℕ) := D 2 3 :: rep k (P 2 1 6)

theorem duplicar (r : ℕ) (x : Evento) : List.replicate (r+1) x=List.replicate r x ++ [x] := List.replicate_succ'

private theorem previo (s : Senal) (h : Nat) (l : Lista) (n : ℕ)
    (x : h<s.tiempo) (y : ∀ t ∈ l, h<t.tiempo) :
    ∀ t ∈ rep n s ++ l, h<t.tiempo := by
  intro t ht
  rcases List.mem_append.mp ht with w|w
  · rw [(List.mem_replicate.mp w).2]
    exact x
  exact y _ w

private theorem simplificar (r m j k w : ℕ) :
    ver 0 (fasesInterior r m j k w)=List.replicate r (simple 0 1) ++
      (simple 0 1)::(List.replicate m (simple 0 2) ++ (simple 0 2)::
      (List.replicate j (simple 0 1) ++ (doble 0)::(List.replicate w (simple 0 1) ++ [fin 0]))) := by
  simp [fasesInterior,ver_unir,ver_cons,ver_nil,ver_vueltas,simple,P,doble,D,fin,F]

theorem pasos_A (r m j k w : ℕ) :
    ver 0 (fasesInterior r m j k w) =
      juntos (aB r j w++[F 0 10]) (aC m++[F 0 10]) := by
  simp only [aB,aC,List.append_assoc,List.cons_append,List.nil_append]
  rw [pasarIzq _ _ _ _ (previo _ _ _ _ (by decide) (by simp [D,F,P])),
      pasarDer _ _ _ _ (previo _ _ _ _ (by decide) (by
        rw [List.forall_mem_cons]
        exact ⟨by decide,previo _ _ _ _ (by decide) (by simp [P,F])⟩)),
      pasarIzq _ _ _ _ (by simp [D,P,F]),salen,
      pasarIzq _ _ _ _ (by simp [P,F]),ultima,simplificar,duplicar,duplicar]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem pasos_B (r m j k w : ℕ) :
    ver 1 (fasesInterior r m j k w) =
      juntos (bA r j w++[F 1 9]) (bC k++[F 1 9]) := by
  simp only [bA,bC,List.append_assoc,List.cons_append]
  rw [pasarIzq _ _ _ _ (by
        rw [List.forall_mem_cons]
        exact ⟨by decide,previo _ _ _ _ (by decide) (by simp [F,P])⟩),salen,
      pasarIzq _ _ _ _ (previo _ _ _ _ (by decide) (by simp [P,F])),
      pasarDer _ _ _ _ (previo _ _ _ _ (by decide) (by simp [P,F])),
      pasarIzq _ _ _ _ (by simp [P,F]),ultima,duplicar]
  simp [fasesInterior,ver_unir,ver_cons,ver_nil,ver_vueltas,simple,P,doble,D,fin,F]

theorem pasos_C (r m j k w : ℕ) :
    ver 2 (fasesInterior r m j k w) =
      juntos (cA m++[F 2 7]) (cB k++[F 2 7]) := by
  simp only [cA,cB,List.append_assoc,List.cons_append,List.nil_append]
  rw [pasarIzq _ _ _ _ (by
        rw [List.forall_mem_cons]
        exact ⟨by decide,previo _ _ _ _ (by decide) (by simp [F,P])⟩),salen,
      pasarDer _ _ _ _ (by simp [P,F]),ultima]
  simp [fasesInterior,ver_unir,ver_cons,ver_nil,ver_vueltas,simple,P,doble,D,fin,F]

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.pasos_A
#print axioms Particion592.Interaccion.Espina.pasos_B
#print axioms Particion592.Interaccion.Espina.pasos_C
