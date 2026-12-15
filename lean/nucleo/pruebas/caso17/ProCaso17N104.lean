import LocCaso17
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg104extra : Nat := tomaNumero% "datos/P17-104.extra"
noncomputable def pg104M : Mundo := presenta baseL 104 pg104extra

private noncomputable def pg104G : Grupo := tomaGrupo% "datos/P17-104.serie"
private theorem pg104Gf0 : pg104G.t.bien pg104M.n pg104M.w := by decide +kernel
private theorem pg104Gf1 : buscar pg104M pg104G.b pg104G.mascara pg104G.t.a pg104G.d.a pg104G.a := by decide +kernel
private theorem pg104Gf2 : buscar pg104M pg104G.b pg104G.mascara pg104G.t.b pg104G.d.b pg104G.l := by decide +kernel
private theorem pg104Gf3 : buscar pg104M pg104G.b pg104G.mascara pg104G.t.c pg104G.d.c pg104G.c := by decide +kernel
private theorem pg104Gf4 : enlaza pg104M pg104G.t pg104G.d 1 pg104G.u := by decide +kernel
private theorem pg104Gf5 : enlaza pg104M pg104G.t pg104G.d 2 pg104G.v := by decide +kernel
private theorem pg104Gf6 : enlaza pg104M pg104G.t pg104G.d 3 pg104G.w := by decide +kernel
private theorem reglaspg104G : Reglas pg104M pg104G :=
  ⟨pg104Gf0,pg104Gf1,pg104Gf2,pg104Gf3,pg104Gf4,pg104Gf5,pg104Gf6⟩

private noncomputable def pg104F : Placa := tomaPlaca% "datos/P17-104.placa"
private theorem pg104Ff0 : pg104F.normal := by decide +kernel
private theorem pg104Ff1 : sinLetras pg104F.n pg104F.nodos := by decide +kernel
private theorem pg104Ff2 : pg104F.giros := by decide +kernel
private theorem pg104Ff3 : seguidas pg104F.m pg104F.nodos pg104F.cola pg104F.reforzar := by decide +kernel
private theorem pg104Ff4 : presenteEn pg104F.n pg104F.nodos pg104F.pago pg104F.acierto := by decide +kernel
private theorem pg104Ff5 : presenteEn pg104F.n pg104F.nodos pg104F.falta pg104F.fallo := by decide +kernel
private theorem pg104Ff6 : buscar pg104M pg104G.b pg104G.mascara pg104F.idiomas pg104F.destinos pg104F.busqueda := by decide +kernel
private theorem pg104Ff7 : saltos pg104M pg104F.n pg104F.nodos pg104F.falta pg104F.idiomas pg104F.destinos := by decide +kernel
private theorem pg104Ff8 : bordes pg104M.n pg104F.n pg104G.t pg104F.nodos pg104F.pago pg104F.cola := by decide +kernel
private theorem pg104Ff9 : pg104F.publica := by decide +kernel
private theorem listapg104F : Lista pg104M pg104G pg104F :=
  ⟨pg104Ff0,pg104Ff1,pg104Ff2,pg104Ff3,pg104Ff4,pg104Ff5,pg104Ff6,pg104Ff7,pg104Ff8,pg104Ff9⟩

private noncomputable def pg104T : TablaProducto := tomaProducto% "datos/P17-104.prod"
private theorem pg104Tf0 : pg104M.w=28 := by decide +kernel
private theorem pg104Tf1 : acaba pg104M.n pg104T.t := by decide +kernel
private theorem pg104Tf2 : registro pg104M.m pg104T.inicio.cant pg104T.t pg104T.inicio.datos := by decide +kernel
private theorem pg104Tf3 : indica pg104M.m pg104T.lista pg104T.inicio.control := by decide +kernel
private theorem pg104Tf4 : carga pg104M.m pg104T.lista pg104T.t pg104T.v pg104T.completar := by decide +kernel
private theorem pg104Tf5 : buscar pg104M pg104T.b pg104T.mascara pg104T.t.a pg104T.d.x pg104T.da := by decide +kernel
private theorem pg104Tf6 : buscar pg104M pg104T.b pg104T.mascara pg104T.t.b pg104T.d.y pg104T.db := by decide +kernel
private theorem pg104Tf7 : enLetra pg104M pg104T.t pg104T.d 1 pg104T.uno := by decide +kernel
private theorem pg104Tf8 : enLetra pg104M pg104T.t pg104T.d 2 pg104T.dos := by decide +kernel
private theorem pg104Tf9 : enLetra pg104M pg104T.t pg104T.d 3 pg104T.tres := by decide +kernel
private theorem pg104Tf10 : porTres pg104M pg104T.t pg104T.v pg104T.d pg104T.separador := by decide +kernel
private theorem prodpg104T : Probada pg104M pg104T :=
  ⟨pg104Tf0,pg104Tf1,pg104Tf2,pg104Tf3,pg104Tf4,pg104Tf5,pg104Tf6,pg104Tf7,pg104Tf8,pg104Tf9,pg104Tf10⟩

private noncomputable def pg104Y0 : Coleccion Testigo := tomaTestigos% "datos/P17-104-0.ped"
private theorem okpg104Y0 : pg104Y0.todas
    (Testigo.ver columnas pg104F.carta pg104T.inicio sinGiros) := by decide +kernel

private noncomputable def pg104Y1 : Coleccion Testigo := tomaTestigos% "datos/P17-104-1.ped"
private theorem okpg104Y1 : pg104Y1.todas
    (Testigo.ver columnas pg104F.carta pg104T.inicio sinGiros) := by decide +kernel

private noncomputable def pg104Y2 : Coleccion Testigo := tomaTestigos% "datos/P17-104-2.ped"
private theorem okpg104Y2 : pg104Y2.todas
    (Testigo.ver columnas pg104F.carta pg104T.inicio sinGiros) := by decide +kernel

noncomputable def pg104Banco : Banco := (Coleccion.rama (bancoP pg104Y0) (Coleccion.rama (bancoP pg104Y1) (bancoP pg104Y2)))

theorem pg104Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg104M A 104) :
    Acredita (Excepcion A columnas) pg104Banco := by
  have a := listapg104F.menu reglaspg104G (M:=A) h
  have u := prodpg104T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (no_gira _) okpg104Y0) (acreditar (aceptaP z a u (no_gira _) okpg104Y1) (aceptaP z a u (no_gira _) okpg104Y2)))

#print axioms pg104Verificado

end Particion592.Nucleo.Caso17
