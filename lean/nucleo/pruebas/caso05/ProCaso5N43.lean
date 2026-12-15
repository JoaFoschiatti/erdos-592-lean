import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg43extra : Nat := tomaNumero% "datos/P5-43.extra"
noncomputable def pg43M : Mundo := presenta baseL 43 pg43extra

private noncomputable def pg43G : Grupo := tomaGrupo% "datos/P5-43.serie"
private theorem pg43Gf0 : pg43G.t.bien pg43M.n pg43M.w := by decide +kernel
private theorem pg43Gf1 : buscar pg43M pg43G.b pg43G.mascara pg43G.t.a pg43G.d.a pg43G.a := by decide +kernel
private theorem pg43Gf2 : buscar pg43M pg43G.b pg43G.mascara pg43G.t.b pg43G.d.b pg43G.l := by decide +kernel
private theorem pg43Gf3 : buscar pg43M pg43G.b pg43G.mascara pg43G.t.c pg43G.d.c pg43G.c := by decide +kernel
private theorem pg43Gf4 : enlaza pg43M pg43G.t pg43G.d 1 pg43G.u := by decide +kernel
private theorem pg43Gf5 : enlaza pg43M pg43G.t pg43G.d 2 pg43G.v := by decide +kernel
private theorem pg43Gf6 : enlaza pg43M pg43G.t pg43G.d 3 pg43G.w := by decide +kernel
private theorem reglaspg43G : Reglas pg43M pg43G :=
  ⟨pg43Gf0,pg43Gf1,pg43Gf2,pg43Gf3,pg43Gf4,pg43Gf5,pg43Gf6⟩

private noncomputable def pg43F : Placa := tomaPlaca% "datos/P5-43.placa"
private theorem pg43Ff0 : pg43F.normal := by decide +kernel
private theorem pg43Ff1 : sinLetras pg43F.n pg43F.nodos := by decide +kernel
private theorem pg43Ff2 : pg43F.giros := by decide +kernel
private theorem pg43Ff3 : seguidas pg43F.m pg43F.nodos pg43F.cola pg43F.reforzar := by decide +kernel
private theorem pg43Ff4 : presenteEn pg43F.n pg43F.nodos pg43F.pago pg43F.acierto := by decide +kernel
private theorem pg43Ff5 : presenteEn pg43F.n pg43F.nodos pg43F.falta pg43F.fallo := by decide +kernel
private theorem pg43Ff6 : buscar pg43M pg43G.b pg43G.mascara pg43F.idiomas pg43F.destinos pg43F.busqueda := by decide +kernel
private theorem pg43Ff7 : saltos pg43M pg43F.n pg43F.nodos pg43F.falta pg43F.idiomas pg43F.destinos := by decide +kernel
private theorem pg43Ff8 : bordes pg43M.n pg43F.n pg43G.t pg43F.nodos pg43F.pago pg43F.cola := by decide +kernel
private theorem pg43Ff9 : pg43F.publica := by decide +kernel
private theorem listapg43F : Lista pg43M pg43G pg43F :=
  ⟨pg43Ff0,pg43Ff1,pg43Ff2,pg43Ff3,pg43Ff4,pg43Ff5,pg43Ff6,pg43Ff7,pg43Ff8,pg43Ff9⟩

private noncomputable def pg43T : TablaProducto := tomaProducto% "datos/P5-43.prod"
private theorem pg43Tf0 : pg43M.w=28 := by decide +kernel
private theorem pg43Tf1 : acaba pg43M.n pg43T.t := by decide +kernel
private theorem pg43Tf2 : registro pg43M.m pg43T.inicio.cant pg43T.t pg43T.inicio.datos := by decide +kernel
private theorem pg43Tf3 : indica pg43M.m pg43T.lista pg43T.inicio.control := by decide +kernel
private theorem pg43Tf4 : carga pg43M.m pg43T.lista pg43T.t pg43T.v pg43T.completar := by decide +kernel
private theorem pg43Tf5 : buscar pg43M pg43T.b pg43T.mascara pg43T.t.a pg43T.d.x pg43T.da := by decide +kernel
private theorem pg43Tf6 : buscar pg43M pg43T.b pg43T.mascara pg43T.t.b pg43T.d.y pg43T.db := by decide +kernel
private theorem pg43Tf7 : enLetra pg43M pg43T.t pg43T.d 1 pg43T.uno := by decide +kernel
private theorem pg43Tf8 : enLetra pg43M pg43T.t pg43T.d 2 pg43T.dos := by decide +kernel
private theorem pg43Tf9 : enLetra pg43M pg43T.t pg43T.d 3 pg43T.tres := by decide +kernel
private theorem pg43Tf10 : porTres pg43M pg43T.t pg43T.v pg43T.d pg43T.separador := by decide +kernel
private theorem prodpg43T : Probada pg43M pg43T :=
  ⟨pg43Tf0,pg43Tf1,pg43Tf2,pg43Tf3,pg43Tf4,pg43Tf5,pg43Tf6,pg43Tf7,pg43Tf8,pg43Tf9,pg43Tf10⟩

private noncomputable def pg43Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-43-0.ped"
private theorem okpg43Y0 : pg43Y0.todas
    (Testigo.ver columnas pg43F.carta pg43T.inicio sinGiros) := by decide +kernel

private noncomputable def pg43Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-43-1.ped"
private theorem okpg43Y1 : pg43Y1.todas
    (Testigo.ver columnas pg43F.carta pg43T.inicio sinGiros) := by decide +kernel

private noncomputable def pg43Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-43-2.ped"
private theorem okpg43Y2 : pg43Y2.todas
    (Testigo.ver columnas pg43F.carta pg43T.inicio sinGiros) := by decide +kernel

private noncomputable def pg43Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-43-3.ped"
private theorem okpg43Y3 : pg43Y3.todas
    (Testigo.ver columnas pg43F.carta pg43T.inicio sinGiros) := by decide +kernel

noncomputable def pg43Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg43Y0) (bancoP pg43Y1)) (Coleccion.rama (bancoP pg43Y2) (bancoP pg43Y3)))

theorem pg43Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg43M A 43) :
    Acredita (Excepcion A columnas) pg43Banco := by
  have a := listapg43F.menu reglaspg43G (M:=A) h
  have u := prodpg43T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg43Y0) (aceptaP z a u (no_gira _) okpg43Y1)) (acreditar (aceptaP z a u (no_gira _) okpg43Y2) (aceptaP z a u (no_gira _) okpg43Y3)))

#print axioms pg43Verificado

end Particion592.Nucleo.Caso5
