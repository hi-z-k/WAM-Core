use wam_core::MachineBuilder;

#[test]
fn html_feature_controls_parser() {
    let mut machine = MachineBuilder::new().build();
    #[cfg(feature = "html")]
    let query = "use_module(library(sgml)), load_html(\"<p>hello</p>\", [_|_], []).";
    #[cfg(not(feature = "html"))]
    let query = "use_module(library(sgml)), catch((load_html(\"<p>hello</p>\", _, []), fail), error(representation_error(feature(html)), _), true).";
    assert!(matches!(machine.run_query(query).next(), Some(Ok(_))));
}

#[test]
fn xml_feature_controls_parser() {
    let mut machine = MachineBuilder::new().build();
    #[cfg(feature = "xml")]
    let query = "use_module(library(sgml)), load_xml(\"<a/>\", [element(a, [], [])], []).";
    #[cfg(not(feature = "xml"))]
    let query = "use_module(library(sgml)), catch((load_xml(\"<a/>\", _, []), fail), error(representation_error(feature(xml)), _), true).";
    assert!(matches!(machine.run_query(query).next(), Some(Ok(_))));
}
