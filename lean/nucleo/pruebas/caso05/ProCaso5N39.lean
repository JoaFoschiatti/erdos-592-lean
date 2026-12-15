import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg39extra : Nat := tomaNumero% "datos/P5-39.extra"
noncomputable def pg39M : Mundo := presenta baseL 39 pg39extra

private noncomputable def pg39G : Grupo := tomaGrupo% "datos/P5-39.serie"
private theorem pg39Gf0 : pg39G.t.bien pg39M.n pg39M.w := by decide +kernel
private theorem pg39Gf1 : buscar pg39M pg39G.b pg39G.mascara pg39G.t.a pg39G.d.a pg39G.a := by decide +kernel
private theorem pg39Gf2 : buscar pg39M pg39G.b pg39G.mascara pg39G.t.b pg39G.d.b pg39G.l := by decide +kernel
private theorem pg39Gf3 : buscar pg39M pg39G.b pg39G.mascara pg39G.t.c pg39G.d.c pg39G.c := by decide +kernel
private theorem pg39Gf4 : enlaza pg39M pg39G.t pg39G.d 1 pg39G.u := by decide +kernel
private theorem pg39Gf5 : enlaza pg39M pg39G.t pg39G.d 2 pg39G.v := by decide +kernel
private theorem pg39Gf6 : enlaza pg39M pg39G.t pg39G.d 3 pg39G.w := by decide +kernel
private theorem reglaspg39G : Reglas pg39M pg39G :=
  ⟨pg39Gf0,pg39Gf1,pg39Gf2,pg39Gf3,pg39Gf4,pg39Gf5,pg39Gf6⟩

private noncomputable def pg39F : Placa := tomaPlaca% "datos/P5-39.placa"
private theorem pg39Ff0 : pg39F.normal := by decide +kernel
private theorem pg39Ff1 : sinLetras pg39F.n pg39F.nodos := by decide +kernel
private theorem pg39Ff2 : pg39F.giros := by decide +kernel
private theorem pg39Ff3 : seguidas pg39F.m pg39F.nodos pg39F.cola pg39F.reforzar := by decide +kernel
private theorem pg39Ff4 : presenteEn pg39F.n pg39F.nodos pg39F.pago pg39F.acierto := by decide +kernel
private theorem pg39Ff5 : presenteEn pg39F.n pg39F.nodos pg39F.falta pg39F.fallo := by decide +kernel
private theorem pg39Ff6 : buscar pg39M pg39G.b pg39G.mascara pg39F.idiomas pg39F.destinos pg39F.busqueda := by decide +kernel
private theorem pg39Ff7 : saltos pg39M pg39F.n pg39F.nodos pg39F.falta pg39F.idiomas pg39F.destinos := by decide +kernel
private theorem pg39Ff8 : bordes pg39M.n pg39F.n pg39G.t pg39F.nodos pg39F.pago pg39F.cola := by decide +kernel
private theorem pg39Ff9 : pg39F.publica := by decide +kernel
private theorem listapg39F : Lista pg39M pg39G pg39F :=
  ⟨pg39Ff0,pg39Ff1,pg39Ff2,pg39Ff3,pg39Ff4,pg39Ff5,pg39Ff6,pg39Ff7,pg39Ff8,pg39Ff9⟩

private noncomputable def pg39T : TablaProducto := tomaProducto% "datos/P5-39.prod"
private theorem pg39Tf0 : pg39M.w=28 := by decide +kernel
private theorem pg39Tf1 : acaba pg39M.n pg39T.t := by decide +kernel
private theorem pg39Tf2 : registro pg39M.m pg39T.inicio.cant pg39T.t pg39T.inicio.datos := by decide +kernel
private theorem pg39Tf3 : indica pg39M.m pg39T.lista pg39T.inicio.control := by decide +kernel
private theorem pg39Tf4 : carga pg39M.m pg39T.lista pg39T.t pg39T.v pg39T.completar := by decide +kernel
private theorem pg39Tf5 : buscar pg39M pg39T.b pg39T.mascara pg39T.t.a pg39T.d.x pg39T.da := by decide +kernel
private theorem pg39Tf6 : buscar pg39M pg39T.b pg39T.mascara pg39T.t.b pg39T.d.y pg39T.db := by decide +kernel
private theorem pg39Tf7 : enLetra pg39M pg39T.t pg39T.d 1 pg39T.uno := by decide +kernel
private theorem pg39Tf8 : enLetra pg39M pg39T.t pg39T.d 2 pg39T.dos := by decide +kernel
private theorem pg39Tf9 : enLetra pg39M pg39T.t pg39T.d 3 pg39T.tres := by decide +kernel
private theorem pg39Tf10 : porTres pg39M pg39T.t pg39T.v pg39T.d pg39T.separador := by decide +kernel
private theorem prodpg39T : Probada pg39M pg39T :=
  ⟨pg39Tf0,pg39Tf1,pg39Tf2,pg39Tf3,pg39Tf4,pg39Tf5,pg39Tf6,pg39Tf7,pg39Tf8,pg39Tf9,pg39Tf10⟩

private noncomputable def pg39Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-39-0.ped"
private theorem okpg39Y0 : pg39Y0.todas
    (Testigo.ver columnas pg39F.carta pg39T.inicio sinGiros) := by decide +kernel

private noncomputable def pg39Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-39-1.ped"
private theorem okpg39Y1 : pg39Y1.todas
    (Testigo.ver columnas pg39F.carta pg39T.inicio sinGiros) := by decide +kernel

private noncomputable def pg39Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-39-2.ped"
private theorem okpg39Y2 : pg39Y2.todas
    (Testigo.ver columnas pg39F.carta pg39T.inicio sinGiros) := by decide +kernel

private noncomputable def pg39Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-39-3.ped"
private theorem okpg39Y3 : pg39Y3.todas
    (Testigo.ver columnas pg39F.carta pg39T.inicio sinGiros) := by decide +kernel

private noncomputable def pg39Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-39-4.ped"
private theorem okpg39Y4 : pg39Y4.todas
    (Testigo.ver columnas pg39F.carta pg39T.inicio sinGiros) := by decide +kernel

noncomputable def pg39Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg39Y0) (bancoP pg39Y1)) (Coleccion.rama (bancoP pg39Y2) (Coleccion.rama (bancoP pg39Y3) (bancoP pg39Y4))))

theorem pg39Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg39M A 39) :
    Acredita (Excepcion A columnas) pg39Banco := by
  have a := listapg39F.menu reglaspg39G (M:=A) h
  have u := prodpg39T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg39Y0) (aceptaP z a u (no_gira _) okpg39Y1)) (acreditar (aceptaP z a u (no_gira _) okpg39Y2) (acreditar (aceptaP z a u (no_gira _) okpg39Y3) (aceptaP z a u (no_gira _) okpg39Y4))))

#print axioms pg39Verificado

end Particion592.Nucleo.Caso5
